// C++ runtime symbols Zig's libc++abi for WASI lacks (`build.zig`).
#include <stddef.h>

// No exception runtime. With one thread HiGHS throws only on internal errors,
// out-of-memory and malformed model files (which mica never passes), so a
// throw traps.
static unsigned char exception_buffer[256];
void *__cxa_allocate_exception(size_t size) {
  (void)size;
  return exception_buffer;
}
void __cxa_throw(void *exception, void *type, void (*destructor)(void *)) {
  (void)exception;
  (void)type;
  (void)destructor;
  __builtin_trap();
}

// Destructors of thread_local objects: the one thread never exits before the
// module goes away.
int __cxa_thread_atexit(void (*destructor)(void *), void *object, void *dso) {
  (void)destructor;
  (void)object;
  (void)dso;
  return 0;
}
