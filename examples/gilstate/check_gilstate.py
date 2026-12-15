"""Check attachment, saved associations and cleanup on fresh native workers."""
import ctypes
import sys

LOCKED, UNLOCKED = 0, 1
attached = ctypes.PyDLL(sys.argv[1])
saved = ctypes.CDLL(sys.argv[1])
for lib in (attached, saved):
    lib.client_this_state.argtypes = []
    lib.client_this_state.restype = ctypes.c_void_p
    for name in ("client_balanced", "client_nested"):
        fn = getattr(lib, name)
        fn.argtypes = []
        fn.restype = ctypes.c_uint

attached.client_ensure.argtypes = []
attached.client_ensure.restype = ctypes.c_uint
attached.client_release.argtypes = [ctypes.c_uint]
attached.client_release.restype = None
saved.check_fresh_worker.argtypes = []
saved.check_fresh_worker.restype = ctypes.c_int

original = attached.client_this_state()
assert original
outer = attached.client_ensure()
try:
    assert outer == LOCKED
    assert attached.client_balanced() == LOCKED
    assert attached.client_nested() == LOCKED
    assert attached.client_this_state() == original

    # CDLL detaches temporarily. The automatic association survives.
    assert saved.client_this_state() == original
    assert saved.client_balanced() == UNLOCKED
    assert saved.client_nested() == LOCKED
    assert saved.client_this_state() == original
finally:
    attached.client_release(outer)

# Release the GIL while joining. Each worker starts with empty TLS.
for _ in range(3):
    assert saved.check_fresh_worker()
assert attached.client_this_state() == original
