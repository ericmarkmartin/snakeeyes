"""Resolution, re-entrant cache checks and fromlist dispatch."""

import ctypes as c
import importlib._bootstrap as bootstrap
import sys
import types
import warnings

lib = c.PyDLL(sys.argv[1])
objects, raw, top = lib.client_objects, lib.client_bytes, lib.client_top
for fn, name_type in [(objects, c.c_void_p), (raw, c.c_char_p)]:
    fn.argtypes = (name_type, c.c_void_p, c.c_void_p, c.c_void_p, c.c_int)
    fn.restype = c.py_object
top.argtypes = (c.py_object,)
top.restype = c.py_object


def load(name, g=None, f=None, level=0, local=None):
    return objects(id(name), id(g), id(local), id(f), level)


def expect(exc, fn, *args):
    try:
        fn(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


expect(ValueError, objects, None, None, None, None, 0)
expect(TypeError, top, None)
expect(ValueError, top, "")
expect(ValueError, load, "a", None, None, -1)
expect(UnicodeDecodeError, raw, b"\xff", None, None, None, 0)
expect(KeyError, objects, id("part"), None, None, None, 1)
expect(TypeError, load, "part", object(), None, 1)

root = "_snakeeyes_import_level"
child = root + ".sub"
leaf = child + ".leaf"
pkg = types.ModuleType(root)
pkg.__path__ = []
sub, value = object(), object()
entries = {root: pkg, child: sub, leaf: value}
assert entries.keys().isdisjoint(sys.modules)
sys.modules.update(entries)
audit_names = []


def record(event, args):
    if event == "import" and args[0] in entries:
        audit_names.append(args[0])


sys.addaudithook(record)
old_load = bootstrap._find_and_load
old_handle = bootstrap._handle_fromlist
try:
    assert top(leaf) is pkg
    assert raw(leaf.encode(), None, None, None, 0) is pkg
    assert load(leaf, object(), ["x"], 0, object()) is value
    g = {"__package__": root}
    assert load("sub.leaf", g, (), 1) is sub
    assert load("sub.leaf", g, ["x"], 1) is value
    assert load("", g, None, 1) is pkg
    assert load("sub", {"__package__": child}, None, 2) is sub
    spec = types.SimpleNamespace(parent=root)
    assert load("sub", {"__spec__": spec}, None, 1) is sub
    assert load("sub", {"__package__": None, "__spec__": spec}, None, 1) is sub
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        expect(DeprecationWarning, load, "", {**g, "__spec__": types.SimpleNamespace(parent="x")}, None, 1)
        expect(ImportWarning, load, "sub", {"__name__": child}, None, 1)
        warnings.simplefilter("ignore", ImportWarning)
        assert load("sub", {"__name__": child}, None, 1) is sub
        assert load("sub", {"__name__": root, "__path__": False}, None, 1) is sub
        expect(ImportError, load, "sub", {"__name__": root}, None, 1)
        expect(KeyError, load, "sub", {}, None, 1)
        expect(TypeError, load, "sub", {"__name__": 3}, None, 1)
    expect(TypeError, load, "", {"__package__": 1}, None, 1)
    expect(TypeError, load, "", {"__spec__": types.SimpleNamespace(parent=1)}, None, 1)
    expect(ImportError, load, "", {"__package__": ""}, None, 1)
    expect(ImportError, load, "", g, None, 2)
    del sys.modules[child]
    expect(KeyError, load, "sub.leaf", g, (), 1)
    sys.modules[child] = sub

    class Exploding:
        def __bool__(self):
            raise ArithmeticError

    expect(ArithmeticError, load, leaf, None, Exploding())
    requested = ["entry"]
    calls = []

    def handle(obj, f, importer):
        calls.append((obj, f))
        return value

    bootstrap._handle_fromlist = handle
    assert load(root, None, requested) is value
    assert calls == [(pkg, requested)]
    assert audit_names == []

    def find(key, importer):
        assert key == root
        return sub

    bootstrap._find_and_load = find
    sys.modules[root] = None
    assert top(root) is sub
    del sys.modules[root]
    assert top(root) is sub

    class Replaced:
        @property
        def __spec__(self):
            sys.modules[root] = pkg
            return None

    sys.modules[root] = Replaced()
    assert top(root) is sub
    assert sys.modules[root] is pkg
    assert audit_names == [root] * 3
finally:
    bootstrap._find_and_load = old_load
    bootstrap._handle_fromlist = old_handle
    for key in entries:
        sys.modules.pop(key, None)
