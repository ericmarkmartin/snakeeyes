import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
lib.inspect_conversion.argtypes = lib.client_as_ssize.argtypes = [ctypes.py_object]
lib.inspect_conversion.restype = ctypes.c_int
lib.client_as_ssize.restype = ctypes.c_ssize_t


class IndexOnly:
    def __index__(self):
        raise AssertionError("unexpected __index__ dispatch")


class Integer(int):
    def __int__(self):
        raise AssertionError("unexpected __int__ dispatch")


for n in (0, -1, -sys.maxsize - 1, sys.maxsize, Integer(-7), True):
    assert lib.client_as_ssize(n) == n
    assert lib.inspect_conversion(n) == 0

for obj, code, exception in (
    (IndexOnly(), 1, TypeError),
    (sys.maxsize + 1, 2, OverflowError),
    (-sys.maxsize - 2, 2, OverflowError),
):
    assert lib.inspect_conversion(obj) == code
    try:
        lib.client_as_ssize(obj)
    except exception:
        pass
    else:
        raise AssertionError("expected conversion error")

lib.client_discard_conversion.argtypes = [ctypes.py_object]
lib.client_discard_conversion.restype = ctypes.c_void_p
for obj in (-1, sys.maxsize + 1, IndexOnly()):
    assert lib.client_discard_conversion(obj) is None

events = []


class FinalizedError(Exception):
    def __del__(self):
        events.append(lib.inspect_conversion(-1))


lib.inspect_clear_finalizer.argtypes = [ctypes.py_object]
lib.inspect_clear_finalizer.restype = ctypes.c_int
assert lib.inspect_clear_finalizer(FinalizedError) == 1
assert events == [0]

lib.inspect_restore.argtypes = [ctypes.py_object]
lib.inspect_restore.restype = ctypes.c_int
assert lib.inspect_restore(None) == 1
saved = ValueError("same instance")
count = sys.getrefcount(saved)
assert lib.inspect_restore(saved) == 1
assert sys.getrefcount(saved) == count
