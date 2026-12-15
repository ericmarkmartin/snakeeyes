"""Check the two identifier domains and per-interpreter stack configuration."""
import ctypes
import sys
import threading

attached = ctypes.PyDLL(sys.argv[1])
detached = ctypes.CDLL(sys.argv[1])


def entry(library, name, result, *args):
    fn = getattr(library, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


accessors = []
for lib in (attached, detached):
    entry(lib, "client_init", None)()
    accessors.append((
        entry(lib, "client_ident", ctypes.c_ulong),
        entry(lib, "client_native_id", ctypes.c_ulong),
        entry(lib, "client_initialized_ident", ctypes.c_ulong),
    ))


def identities():
    result = threading.get_ident(), threading.get_native_id()
    for ident, kernel, initialized in accessors:
        assert ident() == initialized() == result[0]
        assert kernel() == result[1]
    return result


main = identities()
observed = []
worker = threading.Thread(target=lambda: observed.append(identities()))
worker.start()
worker.join()
assert len(observed) == 1
assert all(main[n] != observed[0][n] for n in (0, 1))

size = ctypes.c_size_t
get_stack = entry(attached, "client_stacksize", size)
set_stack = entry(attached, "client_set_stacksize", ctypes.c_int, size)
configure = entry(attached, "client_configure", size, size)
original = get_stack()
try:
    setting = 2 * 1024 * 1024
    assert configure(setting) == setting
    assert get_stack() == setting
    assert set_stack(32767) == -1
    assert configure(1) == setting
    assert configure(0) == 0
finally:
    assert set_stack(original) == 0
assert get_stack() == original

# Startup already initialized the static type. Do not invoke the
# low-level initializer again on this interpreter.
assert len(sys.thread_info) == 3
assert sys.thread_info.name == "pthread"
assert sys.thread_info.lock in ("semaphore", "mutex+cond")
