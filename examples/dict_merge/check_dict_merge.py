"""Check storage, mapping and iterable merge routes, including callback effects."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
obj = ctypes.py_object
for name in ("merge", "merge_pairs"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [obj, obj, ctypes.c_int]
    fn.restype = ctypes.c_int
lib.client_update.argtypes = [obj, obj]
lib.client_update.restype = ctypes.c_int
lib.client_apply_layers.argtypes = [obj, obj, obj]
lib.client_apply_layers.restype = ctypes.c_int


def fails(error, fn, *args):
    try:
        fn(*args)
    except BaseException as exc:
        assert isinstance(exc, error) if isinstance(error, type) else exc is error
        return str(exc)
    raise AssertionError("expected a merge failure")


class NoMethods(dict):
    def keys(self):
        raise AssertionError("storage merge called keys")

    def __getitem__(self, key):
        raise AssertionError("storage merge fetched a key")

    def __setitem__(self, key, value):
        raise AssertionError("target dispatched __setitem__")


# A dictionary that retains dict_iter bypasses Python overrides.
for replace in (0, 1, -1, 2, -(2**31)):
    source = NoMethods(a=1, b=2)
    target = NoMethods(a=0)
    assert lib.client_merge(target, source, replace) == 0
    assert target == {"a": int(bool(replace)), "b": 2}
    assert lib.client_update(target, target) == 0
    assert lib.client_update(target, {}) == 0
    assert list(target) == ["a", "b"]
    assert lib.client_merge_pairs(target, [("c", 3), ("c", 4)], replace) == 0
    assert dict.__getitem__(target, "c") == (4 if replace else 3)


events = []


class Source(dict):
    # A changed iterator selects the generic mapping route.
    def __iter__(self):
        raise AssertionError("generic merge iterates keys(), not the source")

    def keys(self):
        events.append("keys")
        return ["present", "fresh"]

    def __getitem__(self, key):
        events.append(key)
        target[key] = "callback"
        return "source"


target = {"present": "old"}
assert lib.client_merge(target, Source(), 0) == 0
assert events == ["keys", "fresh"]
# The callback inserted fresh after the membership test. The write wins.
assert target == {"present": "old", "fresh": "source"}
events.clear()
assert lib.client_update(target, Source()) == 0
assert events == ["keys", "present", "fresh"]
assert target == {"present": "source", "fresh": "source"}
fails(AttributeError, lib.client_update, {}, [("a", 1)])

# First default wins. Changes run only on complete success.
target = {"x": 11}
assert lib.client_apply_layers(target, iter([("x", 33), iter(["y", 1]), ("y", 2)]),
                               {"x": 12, "z": 3}) == 0
assert list(target.items()) == [("x", 12), ("y", 1), ("z", 3)]
for error, bad in ((ValueError, ("bad",)), (TypeError, 7), (ValueError, (1, 2, 3))):
    events.clear()
    target = {}
    message = fails(error, lib.client_apply_layers, target, [("kept", 1), bad], Source())
    assert "#1" in message and target == {"kept": 1} and not events

failure = RuntimeError("interrupted")


def broken():
    yield "x", 1
    raise failure


target = {}
fails(failure, lib.client_apply_layers, target, broken(), {"unreachable": 1})
assert target == {"x": 1}


class BrokenMapping:
    def keys(self):
        return ["x", "fail"]

    def __getitem__(self, key):
        if key == "fail":
            raise failure
        return 3


fails(failure, lib.client_apply_layers, target, [("new", 2)], BrokenMapping())
assert target == {"x": 3, "new": 2}


class Equal:
    def __eq__(self, other):
        return isinstance(other, Equal)

    def __hash__(self):
        return 9


resident, incoming = Equal(), Equal()
target = {resident: 0}
assert lib.client_merge_pairs(target, [(incoming, 1)], 1) == 0
assert next(iter(target)) is resident and target[incoming] == 1


class Reenter:
    def __del__(self):
        events.append(target["replace"])
        assert lib.client_update(target, {"nested": True}) == 0


events.clear()
target = {"replace": Reenter()}
assert lib.client_merge_pairs(target, [("replace", 8), ("tail", 9)], 1) == 0
assert events == [8]
assert list(target.items()) == [("replace", 8), ("nested", True), ("tail", 9)]
