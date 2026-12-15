"""Check generic lookup, descriptors, deletion and re-entrant cleanup."""
import ctypes
import sys
from types import SimpleNamespace

lib = ctypes.PyDLL(sys.argv[1])
obj = ctypes.py_object
null = obj()


def function(name, result, *args):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


get = function("generic_get", obj, obj, obj)
put = function("generic_set", ctypes.c_int, obj, obj, obj)
set_get = function("set_get", obj, obj, obj, obj)
get_dict = function("get_dict", obj, obj, ctypes.c_void_p)
set_dict = function("set_dict", ctypes.c_int, obj, obj, ctypes.c_void_p)


def raises(error, fn, *args):
    try:
        fn(*args)
    except error as exc:
        return exc
    raise AssertionError(f"{fn.__name__} should raise {error.__name__}")


events = []
marker = object()
replacement = object()
failure = RuntimeError("stop")


class Data:
    def __get__(self, instance, owner):
        events.append(("get", owner))
        return get_dict(instance, None).get("saved", marker)

    def __set__(self, instance, value):
        events.append(("set", value))
        if value is failure:
            raise failure
        get_dict(instance, None)["saved"] = value

    def __delete__(self, instance):
        events.append("delete")
        del get_dict(instance, None)["saved"]


class NonData:
    def __get__(self, instance, owner):
        events.append("nondata")
        return marker


class WriteOnly:
    def __set__(self, instance, value):
        events.append(("write-only", value))


class Base:
    data = Data()
    fallback = NonData()
    write_only = WriteOnly()
    inherited = marker

    @property
    def missing(self):
        raise AttributeError("from the getter")


class Child(Base):
    # Each of these would change the result of a regular attribute call.
    def __getattribute__(self, name):
        raise AttributeError("overridden")

    def __getattr__(self, name):
        return "fallback from __getattr__"

    def __setattr__(self, name, value):
        raise AssertionError("__setattr__ should be bypassed")


x = Child()
fields = get_dict(x, None)
assert get_dict(x, None) is fields
assert get(x, "inherited") is marker
assert x.inherited == "fallback from __getattr__"
assert raises(AttributeError, get, x, "missing").args == ("from the getter",)
raises(AttributeError, get, x, "absent")
raises(TypeError, get, x, 42)
raises(TypeError, put, x, None, marker)

# A data descriptor runs ahead of an instance entry, including when inherited.
fields["data"] = replacement
assert get(x, "data") is marker
assert set_get(x, "data", None) is None
assert fields["data"] is replacement
assert put(x, "data", null) == 0
assert events == [("get", Child), ("set", None), ("get", Child), "delete"]
events.clear()
assert raises(RuntimeError, set_get, x, "data", failure) is failure
assert events == [("set", failure)]  # no read after an unsuccessful write
events.clear()

# A non-data descriptor and a setter-only descriptor both allow shadowing.
assert get(x, "fallback") is marker
assert set_get(x, "fallback", replacement) is replacement
assert put(x, "fallback", null) == 0
assert get(x, "fallback") is marker
assert get(x, "write_only") is vars(Base)["write_only"]
fields["write_only"] = marker
assert set_get(x, "write_only", replacement) is marker
assert events == ["nondata", "nondata", ("write-only", replacement)]

before = sys.getrefcount(marker)
result = set_get(x, "fresh", marker)
assert result is marker and sys.getrefcount(marker) == before + 2
assert put(x, "fresh", null) == 0 and result is marker
assert sys.getrefcount(marker) == before + 1
del result
assert sys.getrefcount(marker) == before
raises(AttributeError, put, x, "fresh", null)


class NoStorage:
    __slots__ = ()


for fn, args in [(get_dict, (None,)), (set_dict, ({}, None)), (put, ("x", marker))]:
    raises(AttributeError, fn, NoStorage(), *args)
# SimpleNamespace has a separate dictionary. An instance with inline
# values requires a different dictionary replacement protocol.
plain = SimpleNamespace()
for bad in [null, None, 0, []]:
    raises(TypeError, set_dict, plain, bad, None)
    assert get_dict(plain, None) == {}


# An old value can see the new one, then overwrite it before the next call.


class Displaced:
    def __del__(self):
        events.append(get(plain, "a"))
        put(plain, "a", replacement)


plain.a = Displaced()
events.clear()
assert set_get(plain, "a", marker) is replacement
assert events == [marker]


class DisplacedDict:
    def __del__(self):
        events.append(get_dict(plain, None))
        set_dict(plain, {"a": replacement}, None)


plain.a = DisplacedDict()
events.clear()
new = {"a": marker}
assert set_dict(plain, new, None) == 0
assert len(events) == 1 and events[0] is new
assert get(plain, "a") is replacement

# Runtime lookup can also re-enter before a descriptor is invoked.
class Name(str):
    def __hash__(self):
        events.append("hash")
        return super().__hash__()


events.clear()
assert get(plain, Name("a")) is replacement
assert "hash" in events


class FailsOnRead:
    def __get__(self, instance, owner):
        raise failure

    def __set__(self, instance, value):
        instance.committed = value


class Target:
    item = FailsOnRead()


target = Target()
assert raises(RuntimeError, set_get, target, "item", marker) is failure
assert target.committed is marker
