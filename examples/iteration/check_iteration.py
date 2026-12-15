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


class BadGetter:
    def __get__(self, obj, owner):
        events.append("getter")
        raise failure


class Legacy(Sequence):
    __iter__ = BadGetter()
    __aiter__ = BadGetter()


class Disabled(Sequence):
    __iter__ = None


class FailingBody(Sequence):
    def __iter__(self):
        raise failure


events.clear()
assert list(lib.client_get_iter(Legacy())) == [1, 2, 3]
try:
    lib.client_get_aiter(Legacy())
except AttributeError:
    assert events == ["getter", "getter"]
else:
    raise AssertionError("used a sequence as an async iterator")

for source, expected in ((Disabled(), TypeError), (FailingBody(), ValueError)):
    try:
        lib.client_get_iter(source)
    except expected as error:
        if expected is ValueError:
            assert error is failure
    else:
        raise AssertionError("tried __getitem__ after a disabled or failing __iter__")


class RemoveItem:
    def __get__(self, obj, owner):
        class Token:
            def __del__(self):
                events.append("release")
                del owner.__getitem__

        events.append("probe")
        return Token()


class Vanishing:
    __iter__ = BadGetter()
    __getitem__ = RemoveItem()


events.clear()
try:
    lib.client_get_iter(Vanishing())
except SystemError:
    assert events == ["getter", "probe", "release"]
else:
    raise AssertionError("constructed a cursor after losing sequence support")


class Invalid:
    def __del__(self):
        events.append("cleanup")
        Changing.__iter__ = replacement


def replacement(self):
    events.append("replacement")
    return self


class Changing:
    def __iter__(self):
        events.append("initial")
        return Invalid()

    def __next__(self):
        events.append("stop")
        raise StopSubclass()


events.clear()
changing = Changing()
try:
    lib.client_get_iter(changing)
except TypeError:
    assert events == ["initial", "cleanup"]
else:
    raise AssertionError("ignored an invalid iterator")
assert lib.client_get_iter(changing) is changing
assert lib.client_next(changing) is None
assert events == ["initial", "cleanup", "replacement", "stop"]


class NextGetter:
    def __get__(self, obj, owner):
        raise obj.error


class IndirectNext:
    __next__ = NextGetter()


it = IndirectNext()
it.error = StopSubclass()
assert lib.client_next(it) is None
it.error = failure
try:
    lib.client_next(it)
except ValueError as error:
    assert error is failure
else:
    raise AssertionError("swallowed a failing __next__ getter")
