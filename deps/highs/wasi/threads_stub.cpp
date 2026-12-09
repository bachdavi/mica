// The libc++ thread symbols HiGHS references, on WASI (`build.zig`): HiGHS
// is compiled multi-threaded to see their declarations, but mica is
// single-threaded there, so Zig links the libc++ built without threads.
// HiGHS runs with one thread: it starts no worker, steals no task and never
// waits. Locks do nothing; whatever would block or start a thread traps.
#include <condition_variable>
#include <mutex>
#include <thread>
_LIBCPP_BEGIN_NAMESPACE_STD
mutex::~mutex() noexcept {}
void mutex::lock() {}
bool mutex::try_lock() noexcept { return true; }
void mutex::unlock() noexcept {}
condition_variable::~condition_variable() {}
void condition_variable::notify_one() noexcept {}
void condition_variable::notify_all() noexcept {}
void condition_variable::wait(unique_lock<mutex>&) noexcept { __builtin_trap(); }
thread::~thread() {}
void thread::join() { __builtin_trap(); }
void thread::detach() { __builtin_trap(); }
unsigned thread::hardware_concurrency() noexcept { return 1; }
__thread_struct::__thread_struct() : __p_(nullptr) {}
__thread_struct::~__thread_struct() {}
__thread_specific_ptr<__thread_struct>& __thread_local_data() {
  static __thread_specific_ptr<__thread_struct> data;
  return data;
}
_LIBCPP_END_NAMESPACE_STD
