// Force-included into every HiGHS C++ file on WASI (`build.zig`). Zig's
// libc++ for WASI comes without <fstream>; HiGHS needs file streams only to
// read and write model files and logs, which mica never asks it to. These
// streams never open, so every read and write fails as for a missing file.
#ifndef MICA_HIGHS_FSTREAM_SHIM_H
#define MICA_HIGHS_FSTREAM_SHIM_H
#include <fstream>
#include <istream>
#include <ostream>
#include <string>
_LIBCPP_BEGIN_NAMESPACE_STD
template <class C, class T>
class basic_ifstream : public basic_istream<C, T> {
 public:
  basic_ifstream() : basic_istream<C, T>(nullptr) {}
  explicit basic_ifstream(const char*, ios_base::openmode = ios_base::in) : basic_ifstream() {}
  explicit basic_ifstream(const string&, ios_base::openmode = ios_base::in) : basic_ifstream() {}
  void open(const char*, ios_base::openmode = ios_base::in) { this->setstate(ios_base::failbit); }
  void open(const string&, ios_base::openmode = ios_base::in) { this->setstate(ios_base::failbit); }
  bool is_open() const { return false; }
  void close() {}
};
template <class C, class T>
class basic_ofstream : public basic_ostream<C, T> {
 public:
  basic_ofstream() : basic_ostream<C, T>(nullptr) {}
  explicit basic_ofstream(const char*, ios_base::openmode = ios_base::out) : basic_ofstream() {}
  explicit basic_ofstream(const string&, ios_base::openmode = ios_base::out) : basic_ofstream() {}
  void open(const char*, ios_base::openmode = ios_base::out) { this->setstate(ios_base::failbit); }
  void open(const string&, ios_base::openmode = ios_base::out) { this->setstate(ios_base::failbit); }
  bool is_open() const { return false; }
  void close() {}
};
_LIBCPP_END_NAMESPACE_STD
#endif
