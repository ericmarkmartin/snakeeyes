"""Check C guards, identity-based representation guards and recursion limits."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
obj = ctypes.py_object
integer = ctypes.c_int


def entry(name, result=integer, *args):
    fn = getattr(lib, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


limit = entry("client_get_limit")
set_limit = entry("client_set_limit", None, integer)
enter = entry("client_enter", integer, ctypes.c_char_p)
leave = entry("client_leave", None)
guard = entry("client_call_guard", integer, ctypes.c_char_p)
repr_enter = entry("client_repr_enter", integer, obj)
repr_leave = entry("client_repr_leave", None, obj)
repr_guard = entry("client_repr_guard", integer, obj)
budget = entry("guard_budget")
preserves = entry("repr_preserves", integer, obj, obj)

old = sys.getrecursionlimit()
assert limit() == old
assert guard(" in π".encode()) == 0
n = budget()
assert n > 0 and budget() == n
try:
    set_limit(old + 17)
    assert limit() == sys.getrecursionlimit() == old + 17
    assert budget() == n
    assert enter(b" in test") == 0
    try:
        assert budget() == n - 1
    finally:
        leave()
finally:
    set_limit(old)
assert budget() == n


class Sensitive:
    def __eq__(self, other):
        raise AssertionError("must compare identity")


x, y = Sensitive(), Sensitive()
before = sys.getrefcount(x)
assert repr_guard(x) == 0
assert repr_enter(x) == 0
try:
    assert sys.getrefcount(x) == before + 1
    assert repr_guard(x) == 1
    assert repr_enter(x) == 1
    assert repr_guard(y) == 0
    assert repr_guard(x) == 1
finally:
    repr_leave(x)
assert sys.getrefcount(x) == before
assert preserves(x, TypeError("prior"))
assert repr_guard(x) == 0
left, right = [], []
assert repr_enter(left) == 0
try:
    assert repr_guard(right) == 0
finally:
    repr_leave(left)
