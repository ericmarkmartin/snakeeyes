"""Dictionary-specific lookup, reference promotion, and pending exceptions."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("dict_get", "dict_checked", "dict_promote", "new_ref", "dict_ref"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object] * (1 if name == "new_ref" else 2)
    fn.restype = c.c_void_p
lib.client_dict_ref.argtypes = [c.py_object, c.py_object, c.POINTER(c.c_void_p)]
lib.client_dict_ref.restype = c.c_int
release = c.pythonapi.Py_DecRef
release.argtypes = [c.c_void_p]
release.restype = None


class Storage(dict):
    def __getitem__(self, key):
        raise AssertionError("unexpected mapping slot")


marker = object()
d = Storage(present=marker, null=None)
for fn in (lib.client_dict_get, lib.client_dict_checked):
    before = sys.getrefcount(marker)
    assert fn(d, "present") == id(marker)
    assert sys.getrefcount(marker) == before
    assert fn(d, "null") == id(None)
    assert fn(d, "absent") is None

before = sys.getrefcount(marker)
ptr = lib.client_new_ref(marker)
assert ptr == id(marker) and sys.getrefcount(marker) == before + 1
release(ptr)
assert lib.client_dict_promote(d, "absent") is None
ptr = lib.client_dict_promote(d, "present")
assert ptr == id(marker) and sys.getrefcount(marker) == before + 1
del d["present"]
assert sys.getrefcount(marker) == before
release(ptr)
d["present"] = marker

slot = c.c_void_p(1)
assert lib.client_dict_ref(d, "absent", c.byref(slot)) == 0 and slot.value is None
assert lib.client_dict_ref(d, "present", c.byref(slot)) == 1
assert slot.value == id(marker) and sys.getrefcount(marker) == before + 1
release(slot)


failure = KeyError("from __hash__")


class BadKey:
    def __hash__(self):
        d["effect"] = True
        raise failure


for fn in (lib.client_dict_checked, lib.client_dict_promote, lib.client_dict_ref):
    slot = c.c_void_p(1)
    args = [c.byref(slot)] if fn is lib.client_dict_ref else []
    try:
        fn(d, BadKey(), *args)
    except KeyError as exc:
        assert exc is failure and d.pop("effect")
        if args:
            assert slot.value is None
    else:
        raise AssertionError("lost a KeyError from hashing")

events = []
previous = sys.unraisablehook
try:
    sys.unraisablehook = lambda info: events.append(info.exc_value)
    assert lib.client_dict_get(d, BadKey()) is None
finally:
    sys.unraisablehook = previous
assert events == [failure] and d.pop("effect")
