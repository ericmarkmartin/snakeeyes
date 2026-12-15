"""Integer payloads, __index__ effects, and caller-owned overflow storage."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
top = 2**63 - 1
maximum = 2**64 - 1


class Index:
    def __init__(self, n):
        self.n = n

    def __index__(self):
        return self.n


class Subclass(int):
    def __index__(self):
        raise AssertionError("should use the integer payload")


class Broken:
    def __index__(self):
        raise LookupError("index failed")


def expect(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


for name, ty in [("long", c.c_long), ("ll", c.c_longlong), ("ssize", c.c_ssize_t),
                 ("ulong", c.c_ulong), ("ull", c.c_ulonglong), ("size", c.c_size_t)]:
    fn = getattr(lib, "client_from_" + name)
    fn.argtypes = [ty]
    fn.restype = c.py_object
    for n in ([-top-1, -1, 0, top] if ty(-1).value < 0 else [0, top, maximum]):
        result = fn(n)
        assert type(result) is int and result == n

lib.client_from_bool.argtypes = [c.c_long]
lib.client_from_bool.restype = c.py_object
for n in [-top-1, -1, 0, 1, top]:
    assert lib.client_from_bool(n) is bool(n)

for name, ty in [("int", c.c_int), ("long", c.c_long), ("ll", c.c_longlong)]:
    fn = getattr(lib, "client_as_" + name)
    fn.argtypes = [c.py_object]
    fn.restype = ty
    bound = 2**(8*c.sizeof(ty)-1)
    for n in [-bound, -1, 0, bound-1]:
        assert fn(Index(n)) == fn(Subclass(n)) == n
    expect(LookupError, fn, Broken())
    for n in [-bound-1, bound, 2**130]:
        expect(OverflowError, fn, Index(n))

for fn in [lib.client_as_ulong, lib.client_as_ull, lib.client_as_size]:
    fn.argtypes = [c.py_object]
    fn.restype = c.c_uint64
    assert fn(Subclass(maximum)) == maximum
    expect(TypeError, fn, Broken())
    expect(OverflowError, fn, -1)
    expect(OverflowError, fn, maximum+1)

for fn in [lib.client_ulong_mask, lib.client_ull_mask]:
    fn.argtypes = [c.py_object]
    fn.restype = c.c_uint64
    for n in [-(2**200)+7, -1, 0, maximum, 2**140+3]:
        assert fn(Index(n)) == fn(Subclass(n)) == n & maximum
    expect(LookupError, fn, Broken())

for fn in [lib.client_long_overflow, lib.client_ll_overflow]:
    fn.argtypes = [c.py_object, c.POINTER(c.c_int)]
    fn.restype = c.c_int64
    for n, sign in [(-top-2, -1), (-top-1, 0), (-1, 0), (top, 0), (top+1, 1)]:
        flag = c.c_int(42)
        assert fn(Index(n), c.byref(flag)) == (-1 if sign else n)
        assert flag.value == sign
    flag = c.c_int(42)
    expect(LookupError, fn, Broken(), c.byref(flag))
    assert flag.value == 0


direction = lib.client_overflow_direction
direction.argtypes = [c.py_object]
direction.restype = c.c_int
for n, sign in [(-top-2, -1), (-top-1, 0), (-1, 0), (top, 0), (top+1, 1)]:
    assert direction(Index(n)) == direction(Subclass(n)) == sign
expect(LookupError, direction, Broken())
