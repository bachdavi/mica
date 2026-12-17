// A WASI (preview 1) host for running mica.wasm in a browser or in Node:
// arguments, an in-memory file system under one preopened directory "/",
// standard input from a string, and standard output and error collected as
// bytes. It implements what mica imports; links and polling are unsupported.

const errno = {
  success: 0, badf: 8, exist: 20, inval: 28, isdir: 31, noent: 44,
  nosys: 52, notdir: 54, notempty: 55, notsup: 58, spipe: 70,
};
const filetype = { unknown: 0, directory: 3, regular: 4 };
const oflags = { creat: 1, directory: 2, excl: 4, trunc: 8 };
const fdflags = { append: 1 };
const whence = { set: 0, cur: 1, end: 2 };

/// Thrown by `proc_exit`; `run` returns its code.
class Exit {
  constructor(code) { this.code = code; }
}

/// A file's bytes, grown by doubling.
class File {
  constructor(bytes = new Uint8Array(0)) {
    this.bytes = bytes;
    this.size = bytes.length;
  }
  read(offset, length) {
    const end = Math.min(this.size, offset + length);
    return offset >= end ? new Uint8Array(0) : this.bytes.subarray(offset, end);
  }
  write(offset, data) {
    this.resize(Math.max(this.size, offset + data.length));
    this.bytes.set(data, offset);
  }
  resize(size) {
    if (size > this.bytes.length) {
      const grown = new Uint8Array(Math.max(size, 2 * this.bytes.length, 64));
      grown.set(this.bytes.subarray(0, this.size));
      this.bytes = grown;
    } else if (size < this.size) {
      this.bytes.fill(0, size, this.size);
    }
    this.size = size;
  }
  contents() { return this.bytes.slice(0, this.size); }
}

class Directory {
  constructor() { this.entries = new Map(); }
}

const encoder = new TextEncoder();
const decoder = new TextDecoder();

export class Wasi {
  /// `files` maps paths under "/" (without the leading slash, e.g.
  /// "model.mica") to their text.
  constructor({ args = [], env = {}, files = {}, stdin = "" } = {}) {
    this.args = args.map((arg) => encoder.encode(arg + "\0"));
    this.env = Object.entries(env).map(([key, value]) => encoder.encode(`${key}=${value}\0`));
    this.root = new Directory();
    for (const [path, text] of Object.entries(files)) this.writeFile(path, text);
    this.stdin = encoder.encode(stdin);
    this.stdinOffset = 0;
    this.stdout = [];
    this.stderr = [];
    // 0, 1 and 2 are the standard streams; 3 is the preopened "/".
    this.fds = new Map([[3, { node: this.root, name: "/", position: 0 }]]);
    this.nextFd = 4;
    this.memory = null;
  }

  writeFile(path, text) {
    const parts = path.split("/").filter((part) => part !== "");
    let dir = this.root;
    for (const part of parts.slice(0, -1)) {
      if (!dir.entries.has(part)) dir.entries.set(part, new Directory());
      dir = dir.entries.get(part);
    }
    dir.entries.set(parts[parts.length - 1], new File(encoder.encode(text)));
  }

  /// Runs the instance's `_start`; returns its exit code.
  run(instance) {
    this.memory = instance.exports.memory;
    try {
      instance.exports._start();
      return 0;
    } catch (error) {
      if (error instanceof Exit) return error.code;
      throw error;
    }
  }

  output() {
    const join = (chunks) => {
      const bytes = new Uint8Array(chunks.reduce((n, chunk) => n + chunk.length, 0));
      let at = 0;
      for (const chunk of chunks) { bytes.set(chunk, at); at += chunk.length; }
      return decoder.decode(bytes);
    };
    return { stdout: join(this.stdout), stderr: join(this.stderr) };
  }

  view() { return new DataView(this.memory.buffer); }
  bytes(ptr, len) { return new Uint8Array(this.memory.buffer, ptr, len); }
  string(ptr, len) { return decoder.decode(this.bytes(ptr, len)); }

  /// The node at `path` relative to the directory open as `fd`, with its
  /// parent and name; `node` is undefined for a missing last component.
  lookup(fd, path) {
    const base = this.fds.get(fd);
    if (!base || !(base.node instanceof Directory)) return { error: errno.badf };
    const stack = path.startsWith("/") ? [this.root] : [this.root, ...this.ancestry(base.node)];
    const parts = path.split("/").filter((part) => part !== "" && part !== ".");
    if (parts.length === 0) return { node: stack[stack.length - 1], parent: stack[stack.length - 2] ?? this.root, name: "." };
    for (const [i, part] of parts.entries()) {
      const dir = stack[stack.length - 1];
      if (!(dir instanceof Directory)) return { error: errno.notdir };
      if (part === "..") {
        if (stack.length > 1) stack.pop();
        continue;
      }
      const node = dir.entries.get(part);
      if (i === parts.length - 1) return { node, parent: dir, name: part };
      if (node === undefined) return { error: errno.noent };
      stack.push(node);
    }
    const node = stack[stack.length - 1];
    return { node, parent: stack[stack.length - 2] ?? this.root, name: "." };
  }

  /// The directories from the root's child down to `dir`.
  ancestry(dir) {
    const walk = (from, path) => {
      if (from === dir) return path;
      if (!(from instanceof Directory)) return null;
      for (const child of from.entries.values()) {
        const found = walk(child, [...path, child]);
        if (found) return found;
      }
      return null;
    };
    return walk(this.root, []) ?? [];
  }

  pathArg(fd, ptr, len) { return this.lookup(fd, this.string(ptr, len)); }

  writeFilestat(ptr, node) {
    const view = this.view();
    for (let i = 0; i < 64; i += 8) view.setBigUint64(ptr + i, 0n, true);
    view.setBigUint64(ptr + 8, 1n, true);
    view.setUint8(ptr + 16, node instanceof Directory ? filetype.directory : filetype.regular);
    view.setBigUint64(ptr + 24, 1n, true);
    view.setBigUint64(ptr + 32, BigInt(node instanceof File ? node.size : 0), true);
  }

  /// The iovecs at `ptr` as byte arrays into memory.
  iovecs(ptr, count) {
    const view = this.view();
    const result = [];
    for (let i = 0; i < count; i++) result.push(this.bytes(view.getUint32(ptr + 8 * i, true), view.getUint32(ptr + 8 * i + 4, true)));
    return result;
  }

  imports() {
    const sizes = (items, countPtr, sizePtr) => {
      const view = this.view();
      view.setUint32(countPtr, items.length, true);
      view.setUint32(sizePtr, items.reduce((n, item) => n + item.length, 0), true);
      return errno.success;
    };
    const strings = (items, ptrs, buffer) => {
      const view = this.view();
      for (const [i, item] of items.entries()) {
        view.setUint32(ptrs + 4 * i, buffer, true);
        this.bytes(buffer, item.length).set(item);
        buffer += item.length;
      }
      return errno.success;
    };
    const readInto = (fd, iovs, count, offset) => {
      let total = 0;
      for (const target of this.iovecs(iovs, count)) {
        let chunk;
        if (fd === 0) {
          chunk = this.stdin.subarray(this.stdinOffset, this.stdinOffset + target.length);
          this.stdinOffset += chunk.length;
        } else {
          chunk = offset.file.read(offset.at + total, target.length);
        }
        target.set(chunk);
        total += chunk.length;
        if (chunk.length < target.length) break;
      }
      return total;
    };
    const writeFrom = (fd, iovs, count, at) => {
      let total = 0;
      for (const source of this.iovecs(iovs, count)) {
        if (fd === 1) this.stdout.push(source.slice());
        else if (fd === 2) this.stderr.push(source.slice());
        else at.file.write(at.at + total, source);
        total += source.length;
      }
      return total;
    };
    const open = (fd) => this.fds.get(fd);
    const wasi = {
      args_sizes_get: (countPtr, sizePtr) => sizes(this.args, countPtr, sizePtr),
      args_get: (ptrs, buffer) => strings(this.args, ptrs, buffer),
      environ_sizes_get: (countPtr, sizePtr) => sizes(this.env, countPtr, sizePtr),
      environ_get: (ptrs, buffer) => strings(this.env, ptrs, buffer),
      clock_res_get: (_id, ptr) => { this.view().setBigUint64(ptr, 1000n, true); return errno.success; },
      clock_time_get: (id, _precision, ptr) => {
        const ms = id === 0 ? Date.now() : performance.now();
        this.view().setBigUint64(ptr, BigInt(Math.round(ms * 1e6)), true);
        return errno.success;
      },
      random_get: (ptr, len) => {
        for (let at = 0; at < len; at += 65536) crypto.getRandomValues(this.bytes(ptr + at, Math.min(65536, len - at)));
        return errno.success;
      },
      sched_yield: () => errno.success,
      poll_oneoff: () => errno.nosys,
      proc_exit: (code) => { throw new Exit(code); },
      fd_fdstat_get: (fd, ptr) => {
        const view = this.view();
        let type = filetype.unknown;
        if (fd > 2) {
          const entry = open(fd);
          if (!entry) return errno.badf;
          type = entry.node instanceof Directory ? filetype.directory : filetype.regular;
        }
        view.setUint8(ptr, type);
        view.setUint16(ptr + 2, 0, true);
        view.setBigUint64(ptr + 8, 0xffffffffffffffffn, true);
        view.setBigUint64(ptr + 16, 0xffffffffffffffffn, true);
        return errno.success;
      },
      fd_fdstat_set_flags: () => errno.success,
      fd_prestat_get: (fd, ptr) => {
        if (fd !== 3) return errno.badf;
        this.view().setUint8(ptr, 0);
        this.view().setUint32(ptr + 4, 1, true);
        return errno.success;
      },
      fd_prestat_dir_name: (fd, ptr, len) => {
        if (fd !== 3) return errno.badf;
        this.bytes(ptr, len).set(encoder.encode("/").subarray(0, len));
        return errno.success;
      },
      fd_filestat_get: (fd, ptr) => {
        if (fd <= 2) {
          for (let i = 0; i < 64; i += 8) this.view().setBigUint64(ptr + i, 0n, true);
          return errno.success;
        }
        const entry = open(fd);
        if (!entry) return errno.badf;
        this.writeFilestat(ptr, entry.node);
        return errno.success;
      },
      fd_filestat_set_size: (fd, size) => {
        const entry = open(fd);
        if (!entry || !(entry.node instanceof File)) return errno.badf;
        entry.node.resize(Number(size));
        return errno.success;
      },
      fd_filestat_set_times: () => errno.success,
      fd_read: (fd, iovs, count, readPtr) => {
        if (fd === 0) {
          this.view().setUint32(readPtr, readInto(0, iovs, count, null), true);
          return errno.success;
        }
        const entry = open(fd);
        if (!entry) return errno.badf;
        if (!(entry.node instanceof File)) return errno.isdir;
        const n = readInto(fd, iovs, count, { file: entry.node, at: entry.position });
        entry.position += n;
        this.view().setUint32(readPtr, n, true);
        return errno.success;
      },
      fd_pread: (fd, iovs, count, offset, readPtr) => {
        const entry = open(fd);
        if (!entry) return errno.badf;
        if (!(entry.node instanceof File)) return errno.isdir;
        this.view().setUint32(readPtr, readInto(fd, iovs, count, { file: entry.node, at: Number(offset) }), true);
        return errno.success;
      },
      fd_write: (fd, iovs, count, writtenPtr) => {
        if (fd === 1 || fd === 2) {
          this.view().setUint32(writtenPtr, writeFrom(fd, iovs, count, null), true);
          return errno.success;
        }
        const entry = open(fd);
        if (!entry) return errno.badf;
        if (!(entry.node instanceof File)) return errno.isdir;
        if (entry.flags & fdflags.append) entry.position = entry.node.size;
        const n = writeFrom(fd, iovs, count, { file: entry.node, at: entry.position });
        entry.position += n;
        this.view().setUint32(writtenPtr, n, true);
        return errno.success;
      },
      fd_pwrite: (fd, iovs, count, offset, writtenPtr) => {
        const entry = open(fd);
        if (!entry) return errno.badf;
        if (!(entry.node instanceof File)) return errno.isdir;
        this.view().setUint32(writtenPtr, writeFrom(fd, iovs, count, { file: entry.node, at: Number(offset) }), true);
        return errno.success;
      },
      fd_seek: (fd, offset, how, resultPtr) => {
        if (fd <= 2) return errno.spipe;
        const entry = open(fd);
        if (!entry) return errno.badf;
        const size = entry.node instanceof File ? entry.node.size : 0;
        const base = how === whence.set ? 0 : how === whence.cur ? entry.position : size;
        const position = base + Number(offset);
        if (position < 0) return errno.inval;
        entry.position = position;
        this.view().setBigUint64(resultPtr, BigInt(position), true);
        return errno.success;
      },
      fd_sync: () => errno.success,
      fd_close: (fd) => {
        if (!this.fds.delete(fd)) return errno.badf;
        return errno.success;
      },
      fd_readdir: (fd, buf, len, cookie, usedPtr) => {
        const entry = open(fd);
        if (!entry) return errno.badf;
        if (!(entry.node instanceof Directory)) return errno.notdir;
        const names = [...entry.node.entries.keys()];
        const view = this.view();
        let used = 0;
        for (let i = Number(cookie); i < names.length && used < len; i++) {
          const name = encoder.encode(names[i]);
          const record = new Uint8Array(24 + name.length);
          const record_view = new DataView(record.buffer);
          record_view.setBigUint64(0, BigInt(i + 1), true);
          record_view.setBigUint64(8, BigInt(i + 1), true);
          record_view.setUint32(16, name.length, true);
          record_view.setUint8(20, entry.node.entries.get(names[i]) instanceof Directory ? filetype.directory : filetype.regular);
          record.set(name, 24);
          // A record that does not fit is truncated: the reader asks again.
          const n = Math.min(record.length, len - used);
          this.bytes(buf + used, n).set(record.subarray(0, n));
          used += n;
        }
        view.setUint32(usedPtr, used, true);
        return errno.success;
      },
      path_open: (fd, _dirflags, ptr, len, flags, _rightsBase, _rightsInheriting, fdFlags, fdPtr) => {
        const found = this.pathArg(fd, ptr, len);
        if (found.error) return found.error;
        let node = found.node;
        if (node === undefined) {
          if (!(flags & oflags.creat)) return errno.noent;
          node = new File();
          found.parent.entries.set(found.name, node);
        } else if (flags & oflags.excl) {
          return errno.exist;
        }
        if (flags & oflags.directory && !(node instanceof Directory)) return errno.notdir;
        if (flags & oflags.trunc && node instanceof File) node.resize(0);
        const opened = this.nextFd++;
        this.fds.set(opened, { node, position: 0, flags: fdFlags });
        this.view().setUint32(fdPtr, opened, true);
        return errno.success;
      },
      path_filestat_get: (fd, _flags, ptr, len, statPtr) => {
        const found = this.pathArg(fd, ptr, len);
        if (found.error) return found.error;
        if (found.node === undefined) return errno.noent;
        this.writeFilestat(statPtr, found.node);
        return errno.success;
      },
      path_filestat_set_times: () => errno.success,
      path_create_directory: (fd, ptr, len) => {
        const found = this.pathArg(fd, ptr, len);
        if (found.error) return found.error;
        if (found.node !== undefined) return errno.exist;
        found.parent.entries.set(found.name, new Directory());
        return errno.success;
      },
      path_remove_directory: (fd, ptr, len) => {
        const found = this.pathArg(fd, ptr, len);
        if (found.error) return found.error;
        if (found.node === undefined) return errno.noent;
        if (!(found.node instanceof Directory)) return errno.notdir;
        if (found.node.entries.size !== 0) return errno.notempty;
        found.parent.entries.delete(found.name);
        return errno.success;
      },
      path_unlink_file: (fd, ptr, len) => {
        const found = this.pathArg(fd, ptr, len);
        if (found.error) return found.error;
        if (found.node === undefined) return errno.noent;
        if (found.node instanceof Directory) return errno.isdir;
        found.parent.entries.delete(found.name);
        return errno.success;
      },
      path_rename: (fd, ptr, len, newFd, newPtr, newLen) => {
        const from = this.pathArg(fd, ptr, len);
        const to = this.pathArg(newFd, newPtr, newLen);
        if (from.error) return from.error;
        if (to.error) return to.error;
        if (from.node === undefined) return errno.noent;
        from.parent.entries.delete(from.name);
        to.parent.entries.set(to.name, from.node);
        return errno.success;
      },
      path_link: () => errno.notsup,
      path_symlink: () => errno.notsup,
      path_readlink: () => errno.inval,
    };
    return { wasi_snapshot_preview1: wasi };
  }
}
