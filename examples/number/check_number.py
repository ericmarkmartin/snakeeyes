"""Numeric handlers can return the receiver, a different object, or an error."""
import ctypes
import operator
import sys
import warnings

lib = ctypes.PyDLL(sys.argv[1])
failure = ValueError("handler failed")


def fail(self):
    raise failure


def expect_error(fn, obj, expected):
    try:
        fn(obj)
    except expected as error:
        if expected is ValueError:
            assert error is failure
    else:
        raise AssertionError("expected a numeric error")


for name, method, oracle in (
    ("positive", "__pos__", operator.pos),
    ("negative", "__neg__", operator.neg),
    ("invert", "__invert__", operator.invert),
    ("absolute", "__abs__", abs),
):
    client = getattr(lib, "client_" + name)
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.py_object
    for n in (0, 5, -1, -(2**90)):
        assert client(n) == oracle(n)
    obj = type("Alias", (), {method: lambda self: self})()
    count = sys.getrefcount(obj)
    returned = client(obj)
    assert returned is obj and sys.getrefcount(obj) == count + 1
    del returned
    assert sys.getrefcount(obj) == count
    assert client(type("Arbitrary", (), {method: lambda self: None})()) is None
    expect_error(client, type("Fails", (), {method: fail})(), ValueError)
    expect_error(client, object(), TypeError)

for client in (lib.client_hash, lib.client_unhashable):
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.c_ssize_t

for n in (-1, 0, -5, 2**100):
    obj = type("Hashed", (), {"__hash__": lambda self: n})()
    assert lib.client_hash(obj) == hash(n)
expect_error(lib.client_hash, [], TypeError)
expect_error(lib.client_hash, type("Fails", (), {"__hash__": fail})(), ValueError)
expect_error(lib.client_unhashable, 42, TypeError)



def callback_hash(n):
    value = n
    if not -sys.maxsize - 1 <= n <= sys.maxsize:
        value = abs(n) % sys.hash_info.modulus
        if n < 0:
            value = -value
    return -2 if value == -1 else value


# A fitting return value is kept even if normal int hashing reduces it.
P = sys.hash_info.modulus
for n in (0, 1, -1, 2, -2, P - 1, P, P + 1, -P, -P - 1,
          sys.maxsize, -sys.maxsize - 1, sys.maxsize + 1, -sys.maxsize - 2,
          P * 17, -P * 17, P * 17 + 1, -P * 17 - 1, 2**122, -(2**122)):
    obj = type("Hashed", (), {"__hash__": lambda self: n})()
    assert lib.client_hash(obj) == callback_hash(n)
    assert lib.client_hash(n) == hash(n)
assert callback_hash(P) != hash(P)

events = []


class Unavailable:
    def __get__(self, instance, owner):
        events.append("bind")
        owner.__hash__ = lambda self: -1
        raise failure


class Device:
    __hash__ = Unavailable()


obj = Device()
obj.__hash__ = lambda: 9
expect_error(lib.client_hash, obj, TypeError)
assert lib.client_hash(obj) == -2
assert events == ["bind"], events
failure.__traceback__ = None


class NoneDescriptor:
    def __get__(self, instance, owner):
        return None


class Disabled:
    __hash__ = NoneDescriptor()


expect_error(lib.client_hash, Disabled(), TypeError)


class IndexOnly:
    def __index__(self):
        raise AssertionError("hash should not use __index__")

    def __del__(self):
        events.append("drop-invalid")


class LongSubclass(int):
    def __hash__(self):
        raise AssertionError("hash must use the built-in integer fallback")

    def __index__(self):
        raise AssertionError("hash should not use __index__")

    def __del__(self):
        events.append("drop-int")


class DynamicHash:
    def __get__(self, instance, owner):
        events.append("bind")
        return BoundHash(instance.value)


class BoundHash:
    def __init__(self, value):
        self.value = value

    def __call__(self):
        events.append("call")
        if self.value is None:
            return IndexOnly()
        return LongSubclass(self.value)

    def __del__(self):
        events.append("drop-method")


class CallbackHash:
    __hash__ = DynamicHash()

    def __init__(self, value):
        self.value = value


for n in (-1, P, sys.maxsize + 1, -(2**122)):
    events.clear()
    assert lib.client_hash(CallbackHash(n)) == callback_hash(n)
    assert events == ["bind", "call", "drop-method", "drop-int"], events
events.clear()
expect_error(lib.client_hash, CallbackHash(None), TypeError)
assert events == ["bind", "call", "drop-method", "drop-invalid"], events
assert lib.client_hash(type("Boolean", (), {"__hash__": lambda self: True})()) == 1


class IntegerSubclass(int):
    def __index__(self):
        raise AssertionError("the integer slots use the stored value")


for n in (0, 1, -1, 2**100, -(2**100)):
    assert lib.client_positive(n) is n
    if n >= 0:
        assert lib.client_absolute(n) is n
    sub = IntegerSubclass(n)
    for fn, expected in (
        (lib.client_positive, n), (lib.client_negative, -n),
        (lib.client_absolute, abs(n)), (lib.client_invert, ~n),
    ):
        result = fn(sub)
        assert type(result) is int and result == expected

with warnings.catch_warnings(record=True) as records:
    warnings.simplefilter("always", DeprecationWarning)
    assert lib.client_invert(True) == -2
    assert len(records) == 1 and records[0].category is DeprecationWarning
with warnings.catch_warnings():
    warnings.simplefilter("error", DeprecationWarning)
    expect_error(lib.client_invert, False, DeprecationWarning)


class FailedGetter:
    def __get__(self, obj, owner):
        raise failure


for fn, name in (
    (lib.client_positive, "__pos__"), (lib.client_negative, "__neg__"),
    (lib.client_absolute, "__abs__"), (lib.client_invert, "__invert__"),
):
    obj = type("ReturnsMarker", (), {name: lambda self: NotImplemented})()
    assert fn(obj) is NotImplemented
    obj = type("BrokenGetter", (), {name: FailedGetter()})()
    expect_error(fn, obj, ValueError)
    failure.__traceback__ = None

lib.client_negate_positive.argtypes = [ctypes.py_object]
lib.client_negate_positive.restype = ctypes.py_object


class ReplaceNegative:
    def __pos__(self):
        events.append("positive")
        type(self).__neg__ = updated
        return self

    def __neg__(self):
        raise AssertionError("used stale __neg__")


def updated(obj):
    events.append("updated")
    return obj


events.clear()
obj = ReplaceNegative()
before = sys.getrefcount(obj)
output = lib.client_negate_positive(obj)
assert output is obj and sys.getrefcount(obj) == before + 1
del output
assert sys.getrefcount(obj) == before
assert events == ["positive", "updated"], events


class Intermediate:
    def __neg__(self):
        events.append("negative")
        return 37

    def __del__(self):
        events.append("released")


class Source:
    def __pos__(self):
        events.append("positive")
        return Intermediate()


events.clear()
assert lib.client_negate_positive(Source()) == 37
assert events == ["positive", "negative", "released"], events
for bad in (type("First", (), {"__pos__": fail})(),
            type("Second", (), {"__pos__": lambda self: self, "__neg__": fail})()):
    before = sys.getrefcount(bad)
    expect_error(lib.client_negate_positive, bad, ValueError)
    failure.__traceback__ = None
    assert sys.getrefcount(bad) == before
assert lib.client_negate_positive(2**100) == -(2**100)



# The target of the first call can run a finalizer before the second
# operation. In particular, it can install __neg__ on the result class.
def run_finalizer_case(mode):
    class Destination:
        def __neg__(self):
            raise AssertionError("used stale __neg__")

    def installed(obj):
        events.append("installed")
        if mode == "failure":
            raise failure
        return obj if mode == "alias" else 37

    class Temporary:
        def __init__(self, receiver):
            self.receiver = receiver

        def __call__(self):
            events.append("call")
            return self.receiver if mode == "alias" else Destination()

        def __del__(self):
            events.append("release callable")
            cls = type(self.receiver) if mode == "alias" else Destination
            cls.__neg__ = installed

    class Descriptor:
        def __get__(self, obj, owner):
            events.append("bind")
            return Temporary(obj)

    class Input(Destination):
        __pos__ = Descriptor()

    events.clear()
    obj = Input()
    obj.__neg__ = lambda: "instance decoy"
    count = sys.getrefcount(obj)
    if mode == "failure":
        expect_error(lib.client_negate_positive, obj, ValueError)
        failure.__traceback__ = None
    else:
        result = lib.client_negate_positive(obj)
        if mode == "alias":
            assert result is obj
            assert sys.getrefcount(obj) == count + 1
        else:
            assert result == 37
        del result
    assert sys.getrefcount(obj) == count
    assert events == ["bind", "call", "release callable", "installed"], events


for mode in ("alias", "different", "failure"):
    run_finalizer_case(mode)
