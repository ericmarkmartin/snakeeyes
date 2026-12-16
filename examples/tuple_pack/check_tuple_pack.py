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


def project_after_release():
    class Input(list):
        def __iter__(self):
            raise AssertionError("packing should never iterate over an element")

        def __len__(self):
            raise AssertionError("packing should never ask for an element's length")

    left, right = empty(), empty()
    assert left is right
    item = Input([object()])
    seen = weakref.ref(item)
    packed = repeat(item)
    del item
    gc.collect()
    projected = packed[1]
    assert projected is seen() is packed[0]
    del packed
    gc.collect()
    assert seen() is projected
    del projected
    gc.collect()
    assert seen() is None


project_after_release()
