"""Exercise native iterator slots, Python methods, completion values and cleanup."""
import ctypes
import sys

obj = ctypes.py_object
ptr = ctypes.c_void_p
lib = ctypes.PyDLL(sys.argv[1])
lib.client_seq_iter.argtypes = [obj]
lib.client_seq_iter.restype = obj
lib.client_call_iter.argtypes = [obj, obj]
lib.client_call_iter.restype = obj
lib.client_send.argtypes = [obj, obj, ctypes.POINTER(ptr)]
lib.client_send.restype = ctypes.c_int
lib.client_take_return.argtypes = [obj, obj]
lib.client_take_return.restype = ptr
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ptr]
decref.restype = None


def check(it, arg, kind, expected):
    slot = ptr(1)
    assert lib.client_send(it, arg, ctypes.byref(slot)) == kind
    assert slot.value == id(expected)
    decref(slot)


def fails(it, arg, error):
    slot = ptr(1)
    try:
        lib.client_send(it, arg, ctypes.byref(slot))
    except BaseException as e:
        assert slot.value is None
        assert isinstance(e, error) if isinstance(error, type) else e is error
    else:
        raise AssertionError("unexpected success")


item = object()
answer = object()


def generator():
    value = yield item
    return value


# am_send handles generator resumption, completion and invalid sends.
gen = generator()
fails(gen, answer, TypeError)
check(gen, None, 1, item)
check(gen, answer, 0, answer)
check(gen, None, 0, None)
check(iter([None]), None, 1, None)
check(iter([]), None, 0, None)
fails(iter([]), item, AttributeError)


class Finished(StopIteration):
    pass


class Methods:
    def __next__(self):
        raise Finished(answer)

    def send(self, arg):
        if arg is self:
            raise Finished(self)
        return arg


class MethodOnly:
    def send(self, arg):
        assert arg is None
        return item


# A None argument uses the next slot only when one exists. A raised
# StopIteration subclass transfers its value, even when it aliases it.
it = Methods()
check(it, None, 0, answer)
check(it, item, 1, item)
check(it, it, 0, it)
check(MethodOnly(), None, 1, item)
failure = ValueError("source failed")


class Broken:
    def __next__(self):
        raise failure


fails(Broken(), None, failure)
try:
    lib.client_take_return(Broken(), None)
except ValueError as e:
    assert e is failure
else:
    raise AssertionError("lost error")

# Release only yielded items. A final result belongs to the caller.
gen = generator()
before = sys.getrefcount(item)
assert lib.client_take_return(gen, None) is None
assert sys.getrefcount(item) == before
before = sys.getrefcount(answer)
owned = lib.client_take_return(gen, answer)
assert owned == id(answer) and sys.getrefcount(answer) == before + 1
decref(owned)
assert sys.getrefcount(answer) == before

events = []


class Ephemeral:
    def __del__(self):
        events.append(lib.client_take_return(iter([None]), None))


assert lib.client_take_return(iter([Ephemeral()]), None) is None
assert events == [None]


class Sequence:
    def __getitem__(self, index):
        events.append(index)
        if index == 2:
            raise IndexError
        return item


seq = Sequence()
before = sys.getrefcount(seq)
it = lib.client_seq_iter(seq)
assert sys.getrefcount(seq) == before + 1
assert list(it) == [item, item]
assert events == [None, 0, 1, 2] and sys.getrefcount(seq) == before
check(it, None, 0, None)
assert events == [None, 0, 1, 2]
try:
    lib.client_seq_iter({})
except SystemError:
    pass
else:
    raise AssertionError("accepted a dictionary as a sequence")


class Sentinel:
    def __eq__(self, other):
        events.append(other)
        if other is None:
            raise failure
        return other is answer


# The equality exception leaves the iterator usable. Equality with
# the sentinel exhausts it and releases both source references.
fn = iter([item, None, answer]).__next__
sentinel = Sentinel()
before = (sys.getrefcount(fn), sys.getrefcount(sentinel))
it = lib.client_call_iter(fn, sentinel)
assert (sys.getrefcount(fn), sys.getrefcount(sentinel)) == tuple(n + 1 for n in before)
check(it, None, 1, item)
fails(it, None, failure)
check(it, None, 0, None)
check(it, None, 0, None)
assert events[-3:] == [item, None, answer]
# The exception's traceback would otherwise keep __eq__'s self alive.
failure.__traceback__ = None
assert (sys.getrefcount(fn), sys.getrefcount(sentinel)) == before


def stop():
    raise Finished(answer)


# A callable iterator consumes StopIteration, including its payload.
# A Python next slot that raises it directly returns that payload above.
check(lib.client_call_iter(stop, sentinel), None, 0, None)


def reenter():
    if active.pop():
        check(nested, None, 0, None)
        return item
    return sentinel


active = [False, True]
nested = lib.client_call_iter(reenter, sentinel)
before = sys.getrefcount(item)
check(nested, None, 0, None)
assert not active and sys.getrefcount(item) == before
