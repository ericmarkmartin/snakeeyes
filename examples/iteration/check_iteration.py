"""Check iterator dispatch, completion, exception identity and ownership."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for name in ("get_iter", "get_aiter", "self_iter", "retain", "next", "skip_error"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [ctypes.py_object]
    fn.restype = ctypes.c_void_p if name in ("next", "skip_error") else ctypes.py_object


class Sequence:
    def __getitem__(self, index):
        return (1, 2, 3)[index]


class Async:
    def __aiter__(self):
        return self

    async def __anext__(self):
        raise StopAsyncIteration


class Bad:
    def __iter__(self):
        return 1

    def __aiter__(self):
        return 1


assert list(lib.client_get_iter(Sequence())) == [1, 2, 3]
aiterator = Async()
assert lib.client_get_aiter(aiterator) is aiterator
for fn, arg in ((lib.client_get_iter, Bad()), (lib.client_get_aiter, Bad()),
                (lib.client_get_aiter, Sequence()), (lib.client_get_iter, object())):
    try:
        fn(arg)
    except TypeError:
        pass
    else:
        raise AssertionError("invalid iterator accepted")

iterator = iter([])
for fn in (lib.client_self_iter, lib.client_retain, lib.client_get_iter):
    before = sys.getrefcount(iterator)
    owned = fn(iterator)
    assert owned is iterator
    assert sys.getrefcount(iterator) == before + 1
    del owned
    assert sys.getrefcount(iterator) == before

# A Python None item is a real object. Only exhaustion yields a null pointer.
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None
it = iter([None, iterator])
for expected in (None, iterator):
    ptr = lib.client_next(it)
    assert ptr == id(expected)
    decref(ptr)
assert lib.client_next(it) is None

events = []


class Item:
    def __del__(self):
        events.append(lib.client_skip_error(iter([])))


class Source:
    def __next__(self):
        return Item()


assert lib.client_skip_error(Source()) is None
assert events == [None]

failure = ValueError("next failed")


class StopSubclass(StopIteration):
    pass


class Raises:
    def __init__(self, error):
        self.error = error

    def __next__(self):
        raise self.error


for fn in (lib.client_next, lib.client_skip_error):
    assert fn(Raises(StopSubclass())) is None
    try:
        fn(Raises(failure))
    except ValueError as error:
        assert error is failure
    else:
        raise AssertionError("lost the iterator exception")
