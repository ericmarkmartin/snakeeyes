"""Check sparse cursor semantics, split tables, ownership and keyword validation."""
import ctypes
import gc
import sys
import weakref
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


# A physical gap precedes a self-reference. Promote that reference twice,
# replacing the next resident before asking for the second value.
d = {0: None}
d[7] = d
d[8] = object()
del d[0]
before = sys.getrefcount(d)
pos = size(0)
first = lib.client_next_value(d, pos)
assert first == id(d) and pos.value == 2
d[8] = d
second = lib.client_next_value(d, pos)
assert second == id(d) and pos.value == 3
del d[8]
assert lib.client_entry_count(d) == 1
assert sys.getrefcount(d) == before + 2
decref(first)
decref(second)
assert sys.getrefcount(d) == before
d.clear()

# Supplying previous pointer bits needs no live handle. A miss preserves
# both outputs and the signed cursor. These extra boundary checks exercise
# CPython 3.13's implementation outside normal start/resume usage.
for invalid in (-sys.maxsize - 1, -1, sys.maxsize):
    pos, key, value = size(invalid), ptr(1), ptr(2)
    assert lib.client_dict_next({"x": 1}, pos, key, value) == 0
    assert (pos.value, key.value, value.value) == (invalid, 1, 2)

lib.inspect_pending_cursor.argtypes = [obj, obj]
lib.inspect_pending_cursor.restype = ctypes.c_int
marker = ValueError("pending")
d = {0: None, 1: marker, 2: None}
del d[0], d[2]
before = sys.getrefcount(marker)
assert lib.inspect_pending_cursor(d, marker) == 1
assert sys.getrefcount(marker) == before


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


# Exercise the general-key loop, including holes and a Unicode subclass.
# A Python-level __class__ disguise cannot substitute for PyUnicode_Check.
class Disguised:
    @property
    def __class__(self):
        return str


class GuardedName(str):
    frozen = False

    def __hash__(self):
        if self.frozen:
            raise AssertionError("validation must not hash a resident key")
        return super().__hash__()

    def __str__(self):
        raise AssertionError("validation must not convert a resident key")


bad = Disguised()
assert isinstance(bad, str)
guard = GuardedName("second")
d = Hidden({0: 0, "first": object(), 1: None, guard: None, 2: None})
d[guard] = d
del d[0], d[1], d[2]
guard.frozen = True
assert lib.client_validate_keywords(d) == 1
d[bad] = d
try:
    lib.client_validate_keywords(d)
except TypeError as error:
    assert error.args == ("keywords must be strings",)
else:
    raise AssertionError("accepted a non-string key")
del d[bad]
assert lib.client_validate_keywords(d) == 1
d.clear()
assert lib.client_validate_keywords(d) == 1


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


# The proxy borrows no stale snapshot. Removing a self-reference and the
# caller's own reference leaves only the proxy's edge into this dictionary.
class Backing(dict):
    pass


backing = Backing(first=object())
backing["second"] = backing
weak = weakref.ref(backing)
proxy = lib.client_dict_proxy(backing)
assert proxy["second"] is backing
del backing["second"]
assert tuple(proxy) == ("first",)
del backing
gc.collect()
assert weak() is not None and proxy["first"] is weak()["first"]
del proxy
gc.collect()
assert weak() is None


class Dynamic:
    def __init__(self):
        self.calls = []

    def __getitem__(self, name):
        self.calls.append(name)
        return name


dynamic = Dynamic()
inner = lib.client_dict_proxy(dynamic)
outer = lib.client_dict_proxy(inner)
assert dynamic.calls == []
assert outer[owned] is owned and dynamic.calls == [owned]


class ListSubclass(list):
    pass


class TupleSubclass(tuple):
    pass


for invalid in (ListSubclass(), TupleSubclass()):
    try:
        lib.client_dict_proxy(invalid)
    except TypeError:
        pass
    else:
        raise AssertionError("sequence subclass accepted as a proxy target")
