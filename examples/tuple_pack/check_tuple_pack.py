"""The original C wrappers call the variadic function in Python.h."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])


def bind(name, n):
    fn = getattr(lib, "client_" + name)
    fn.restype, fn.argtypes = c.py_object, [c.py_object] * n
    return fn


empty = bind("empty", 0)
single = bind("single", 1)
pair = bind("pair", 2)
repeat = bind("repeat", 1)
assert empty() is tuple()


class Item:
    pass


a, b = Item(), Item()
assert single(a) == (a,) and pair(a, b) == (a, b)
assert pair(None, a) == (None, a)
before = sys.getrefcount(a)
both = repeat(a)
assert both[0] is both[1] is a and sys.getrefcount(a) == before + 2
alias = pair(a, a)
assert alias == both and sys.getrefcount(a) == before + 4
del alias
ref = weakref.ref(a)
del a
gc.collect()
assert ref() is both[1]
del both
gc.collect()
assert ref() is None
