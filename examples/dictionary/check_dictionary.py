"""Dictionary-specific lookup, reference promotion, and pending exceptions."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("dict_get", "dict_checked", "dict_promote", "new_ref", "dict_ref", "dict_take"):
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


# A probe restarts after an allocation or resident change. The
# computed query hash survives the restart. A changed value is reread
# without another equality call.
class Query:
    def __hash__(self):
        events.append("hash")
        return 2


class Resident:
    def __hash__(self):
        return 2

    def __eq__(self, other):
        assert other is query
        events.append("equal")
        if case == "replace":
            mapping[self] = replacement
        elif case == "resize":
            if events.count("equal") > 1:
                return True
            mapping.update((k, k) for k in range(100, 114))
            for k in range(100, 114):
                del mapping[k]
        else:
            del mapping[self]
            if case == "error":
                raise equality_failure
        return True


query = Query()
replacement = object()
equality_failure = KeyError("from equality")
for case, result, comparisons in (
    ("replace", replacement, 1), ("resize", marker, 2), ("remove", None, 1)
):
    for fn in (lib.client_dict_get, lib.client_dict_checked,
               lib.client_dict_promote, lib.client_dict_ref):
        events = []
        mapping = {Resident(): marker}
        if fn is lib.client_dict_ref:
            slot = c.c_void_p(1)
            assert fn(mapping, query, c.byref(slot)) == (result is not None)
            ptr = slot.value
        else:
            ptr = fn(mapping, query)
        assert events == ["hash"] + ["equal"] * comparisons, (case, events)
        assert ptr == (id(result) if result is not None else None)
        if ptr and fn in (lib.client_dict_promote, lib.client_dict_ref):
            release(ptr)

case = "error"
for fn in (lib.client_dict_checked, lib.client_dict_promote, lib.client_dict_ref):
    events = []
    mapping = {Resident(): marker}
    slot = c.c_void_p(1)
    args = [c.byref(slot)] if fn is lib.client_dict_ref else []
    try:
        fn(mapping, query, *args)
    except KeyError as exc:
        assert exc is equality_failure
        exc.__traceback__ = None
        if args:
            assert slot.value is None
    else:
        raise AssertionError("lost a KeyError from comparison")
    assert not mapping and events == ["hash", "equal"]

# CPython 3.13.15 dict_getitem reports a hash KeyError above and
# silently clears a KeyError from rich comparison here.
mapping = {Resident(): marker}
events = []
previous = sys.unraisablehook
try:
    sys.unraisablehook = lambda info: events.append(info.exc_value)
    assert lib.client_dict_get(mapping, query) is None
finally:
    sys.unraisablehook = previous
assert events == ["hash", "equal"] and not mapping


class FinalizingKey(Resident):
    def __del__(self):
        events.append("release resident")
        mapping[query] = replacement


case = "remove"
events = []
mapping = {FinalizingKey(): marker}
assert lib.client_dict_checked(mapping, query) == id(replacement)
# The second hash belongs to the insertion in __del__.
assert events == ["hash", "equal", "release resident", "hash"]


# GetItemRef publishes an independent owned result before the second
# operation. A later deletion cannot invalidate that strong reference.
mapping = Storage(present=marker, null=None)
before = sys.getrefcount(marker)
assert lib.client_dict_take(mapping, "missing") is None
ptr = lib.client_dict_take(mapping, "present")
assert ptr == id(marker) and "present" not in mapping
assert sys.getrefcount(marker) == before
release(ptr)
assert sys.getrefcount(marker) == before - 1
ptr = lib.client_dict_take(mapping, "null")
assert ptr == id(None) and not mapping
release(ptr)


class Existing:
    def __hash__(self):
        return 2

    def __eq__(self, other):
        events.append("equal")
        return True


class QueryTwice:
    def __hash__(self):
        events.append("hash")
        if mode == "first":
            raise failure
        if events.count("hash") == 2:
            if mode == "replace":
                mapping[existing] = replacement
            else:
                mapping.clear()
                events.append("cleared")
                if mode == "second":
                    raise failure
        return 2


class ReleaseOnFailure:
    def __del__(self):
        events.append("released")
        mapping["finalizer"] = True


existing = Existing()
query_twice = QueryTwice()
mode = "replace"
events = []
mapping = {existing: marker}
before = sys.getrefcount(marker)
ptr = lib.client_dict_take(mapping, query_twice)
assert ptr == id(marker) and not mapping
assert sys.getrefcount(marker) == before
assert events == ["hash", "equal", "hash", "equal"]
release(ptr)
assert sys.getrefcount(marker) == before - 1

for mode in ("first", "second", "removed"):
    events = []
    mapping = {existing: marker if mode == "first" else ReleaseOnFailure()}
    try:
        lib.client_dict_take(mapping, query_twice)
    except KeyError as error:
        if mode == "removed":
            assert error.args[0] is query_twice
        else:
            assert error is failure
            error.__traceback__ = None
    else:
        raise AssertionError("lost lookup or deletion failure")
    if mode == "first":
        assert mapping[existing] is marker and events == ["hash"]
    else:
        assert events == ["hash", "equal", "hash", "cleared", "released"]
        assert mapping == {"finalizer": True}



# Distinct identities with the same hash. Two owned reads outlive
# deletion of a row, including when it refers back to the container.
class Collision:
    def __hash__(self):
        return 17


left, right = Collision(), Collision()
mapping = {left: left, right: marker}
del mapping[left]
for value in (marker, right, mapping):
    mapping[right] = value
    before = sys.getrefcount(value)
    assert lib.client_dict_get(mapping, right) == id(value)
    assert lib.client_dict_checked(mapping, right) == id(value)
    promoted = lib.client_dict_promote(mapping, right)
    taken = lib.client_dict_take(mapping, right)
    assert promoted == taken == id(value)
    assert not mapping and lib.client_dict_take(mapping, right) is None
    assert sys.getrefcount(value) == before + 1 - (value is right)
    release(promoted)
    release(taken)
    assert sys.getrefcount(value) == before - 1 - (value is right)
