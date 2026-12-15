"""Ownership and failure during UTF-8 key decoding and Python callbacks."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
release = c.pythonapi.Py_DecRef
release.argtypes = [c.c_void_p]
release.restype = None
key = "clé🌿"
encoded = key.encode()
marker = object()


def bind(name, extra=(), result=c.c_int):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object, c.c_char_p, *extra]
    fn.restype = result
    return fn


def fails(error, fn, *args):
    try:
        fn(*args)
    except error as exc:
        return exc
    raise AssertionError(fn)


for fn in [lib.client_unicode, lib.client_intern]:
    fn.argtypes = [c.c_char_p]
    fn.restype = c.py_object
    assert fn(encoded + b"\x00ignored") == key
    fails(UnicodeDecodeError, fn, b"\xff")
assert lib.client_intern(encoded) is lib.client_intern(encoded)


class Target:
    pass


class Storage(dict):
    def fail(self, *args):
        raise AssertionError("mapping override invoked")

    __getitem__ = __setitem__ = __delitem__ = fail


events = []
previous = sys.unraisablehook
try:
    sys.unraisablehook = lambda info: events.append(info.exc_value)
    for kind, obj in [("attr", Target()), ("item", {}), ("dict", Storage())]:
        set_value = bind("set_" + kind, [c.py_object])
        delete = bind("del_" + kind)
        optional = bind("dict_ref" if kind == "dict" else "optional_" + kind, [c.POINTER(c.c_void_p)])
        slot = c.c_void_p(1)
        assert optional(obj, encoded, c.byref(slot)) == 0 and slot.value is None
        assert set_value(obj, encoded, marker) == 0
        count = sys.getrefcount(marker)
        assert optional(obj, encoded, c.byref(slot)) == 1 and slot.value == id(marker)
        assert sys.getrefcount(marker) == count + 1
        release(slot)
        slot.value = 1
        fails(UnicodeDecodeError, optional, obj, b"\xff", c.byref(slot))
        assert slot.value is None
        if kind == "dict":
            get = bind("dict_get", result=c.c_void_p)
            assert get(obj, encoded) == id(marker) and sys.getrefcount(marker) == count
            assert get(obj, b"\xff") is None
        else:
            get = bind("get_" + kind, result=c.py_object)
            check, has = bind("check_" + kind), bind("has_" + kind)
            assert get(obj, encoded) is marker
            assert check(obj, encoded) == has(obj, encoded) == 1
            assert has(obj, b"\xff") == 0
            fails(UnicodeDecodeError, check, obj, b"\xff")
            assert check(obj, b"missing") == has(obj, b"missing") == 0
        assert isinstance(events.pop(), UnicodeDecodeError)
        assert delete(obj, encoded) == 0
        assert optional(obj, encoded, c.byref(slot)) == 0 and slot.value is None

    failure = RuntimeError("callback")

    class Broken:
        def __getattr__(self, name):
            raise failure

        __getitem__ = __getattr__

    for kind in ("attr", "item"):
        assert bind("has_" + kind)(Broken(), encoded) == 0
        assert events.pop() is failure
        assert fails(RuntimeError, bind("check_" + kind), Broken(), encoded) is failure
finally:
    sys.unraisablehook = previous


# An exact dictionary can distinguish absence from an exception comparing
# a resident key. A dict subclass goes through the mapping slot instead.
comparison_error = KeyError("comparison")


class Collision:
    def __hash__(self):
        return hash(key)

    def __eq__(self, other):
        assert other == key
        raise comparison_error


class Subclass(dict):
    pass


collision = {Collision(): marker}
optional = bind("optional_item", [c.POINTER(c.c_void_p)])
direct = bind("dict_ref", [c.POINTER(c.c_void_p)])
for fn in [optional, direct]:
    slot = c.c_void_p(1)
    assert fails(KeyError, fn, collision, encoded, c.byref(slot)) is comparison_error
    assert slot.value is None
slot = c.c_void_p(1)
assert optional(Subclass(collision), encoded, c.byref(slot)) == 0
assert slot.value is None

# The decoder can call back into Python before consulting the table.
strict = codecs.lookup_error("strict")
target = {}


def replace_name(error):
    assert isinstance(error, UnicodeDecodeError)
    target[key] = marker
    return key, error.end


try:
    codecs.register_error("strict", replace_name)
    assert bind("get_item", result=c.py_object)(target, b"\xff") is marker
    assert lib.client_unicode(b"\xff") == key
    for fn in [optional, direct]:
        target.clear()
        slot = c.c_void_p()
        assert fn(target, b"\xff", c.byref(slot)) == 1 and slot.value == id(marker)
        release(slot)
finally:
    codecs.register_error("strict", strict)
