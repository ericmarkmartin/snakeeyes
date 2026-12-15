"""Check sparse cursor semantics, split tables, ownership and keyword validation."""
import ctypes
import sys
from types import MappingProxyType


lib = ctypes.PyDLL(sys.argv[1])
ptr = ctypes.c_void_p
obj = ctypes.py_object
size = ctypes.c_ssize_t
lib.client_entry_count.argtypes = [obj]
lib.client_entry_count.restype = size
lib.client_dict_next.argtypes = [obj, ctypes.POINTER(size), ctypes.POINTER(ptr), ctypes.POINTER(ptr)]
lib.client_dict_next.restype = ctypes.c_int
lib.client_validate_keywords.argtypes = [obj]
lib.client_validate_keywords.restype = ctypes.c_int
lib.client_dict_proxy.argtypes = [obj]
lib.client_dict_proxy.restype = obj
lib.client_next_value.argtypes = [obj, ctypes.POINTER(size)]
lib.client_next_value.restype = ptr
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ptr]
decref.restype = None


def walk(d, *, expect_gap=False):
    assert lib.client_entry_count(d) == dict.__len__(d)
    pos, key, value = size(0), ptr(1), ptr(2)
    gap = False
    for k, v in dict.items(d):
        old = pos.value
        assert lib.client_dict_next(d, pos, key, value) == 1
        assert pos.value > old
        gap |= pos.value > old + 1
        assert key.value == id(k) and value.value == id(v)
    assert not expect_gap or gap
    # Neither output nor the position changes at the end.
    before = (pos.value, key.value, value.value)
    assert lib.client_dict_next(d, pos, key, value) == 0
    assert (pos.value, key.value, value.value) == before
    assert lib.client_next_value(d, pos) is None


walk({})
walk({None: None})
for make_key in (str, int):
    d = {make_key(i): i * 2 for i in range(70)}
    for i in range(0, 70, 2):
        del d[make_key(i)]
    del d[make_key(69)]
    walk(d, expect_gap=True)


class Record:
    pass


# Shared key tables can have a different order for each instance.
a, b = Record(), Record()
a.foo, a.bar, a.baz = 1, 2, 3
b.baz, b.bar, b.foo = 4, 5, 6
del a.foo
walk(a.__dict__)
walk(b.__dict__)


class Hidden(dict):
    def __iter__(self):
        raise AssertionError("iteration must bypass overrides")

    def __len__(self):
        raise AssertionError("length must bypass overrides")


walk(Hidden(x=1, y=2))

# A value may be replaced between calls without changing the key set.
d = {"x": object(), "y": object()}
pos = size(0)
key = ptr()
assert lib.client_dict_next(d, pos, key, None) == 1 and key.value == id("x")
owned = object()
d["y"] = owned
before = sys.getrefcount(owned)
value = lib.client_next_value(d, pos)
assert value == id(owned) and sys.getrefcount(owned) == before + 1
del d["y"]
assert sys.getrefcount(owned) == before
decref(value)
assert sys.getrefcount(owned) == before - 1


class Name(str):
    pass


for d in ({}, {Name("a"): 1}, Hidden(ok=2)):
    assert lib.client_validate_keywords(d) == 1
for d, error in (({42: 0}, TypeError), ({"ok": 1, b"bytes": 2}, TypeError), ([], SystemError)):
    try:
        lib.client_validate_keywords(d)
    except error:
        pass
    else:
        raise AssertionError("accepted invalid keywords")


class Indexed:
    def __getitem__(self, key):
        return key


source = {}
before = sys.getrefcount(source)
proxy = lib.client_dict_proxy(source)
assert type(proxy) is MappingProxyType
assert sys.getrefcount(source) == before + 1
source["added"] = owned
assert proxy["added"] is owned
try:
    proxy["x"] = 1
except TypeError:
    pass
else:
    raise AssertionError("writable proxy")
del proxy
assert sys.getrefcount(source) == before
assert lib.client_dict_proxy(Indexed())[owned] is owned
for invalid in ([], (), 7):
    try:
        lib.client_dict_proxy(invalid)
    except TypeError:
        pass
    else:
        raise AssertionError("invalid proxy source accepted")
