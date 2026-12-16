"""Resolution, re-entrant cache checks and fromlist dispatch."""

import codecs
import ctypes as c
import importlib._bootstrap as bootstrap
import sys
import types
import warnings
import weakref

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
direct_audit = None


def record(event, args):
    if event == "import" and args[0] in entries:
        audit_names.append(args[0])
    if event == "import" and direct_audit is not None:
        direct_audit(args[0])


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



def check_direct():
    global direct_audit
    name = "_snakeeyes_direct"
    assert name not in sys.modules
    events = []
    fresh = object()
    other = object()
    missing = object()
    previous_wait = bootstrap._lock_unlock_module

    class Key(str):
        @property
        def __spec__(self):
            events.append("spec")
            return self

        @property
        def _initializing(self):
            events.append("flag")
            return self

        def __bool__(self):
            events.append("truth")
            return True

    class Flag:
        def __bool__(self):
            if mode == "audit raises":
                return True
            events.append("remove")
            del sys.modules[name]
            return False

        def __del__(self):
            events.append("drop flag")
            if mode == "audit raises":
                sys.modules[name] = other

    class Spec:
        @property
        def _initializing(self):
            return Flag()

        def __del__(self):
            if mode == "audit raises":
                events.append(("drop spec", sys.modules[name] is other))
                sys.modules[name] = current()
            else:
                events.append("drop spec")

    class Candidate:
        @property
        def __spec__(self):
            return Spec()

        def __del__(self):
            events.append("retire")
            if mode == "retire installs":
                sys.modules[name] = fresh

    class Waited:
        def __del__(self):
            events.append("drop waiter")
            sys.modules[name] = fresh

    class SecondError(str):
        count = 0

        def __hash__(self):
            self.count += 1
            if self.count == 2:
                events.append("second lookup")
                del sys.modules[name]
                raise KeyError("second lookup")
            return super().__hash__()

    class Dropped:
        def __del__(self):
            events.append("retire")
            observed.append(sys.getrefcount(failed))

    def wait(k):
        events.append("wait")
        if mode == "audit raises":
            assert sys.modules[name] is current()
            return Waited()
        return k

    def audit(key):
        if key != name:
            return
        events.append(("audit", sys.modules.get(name, missing)))
        if mode == "audit installs":
            sys.modules[name] = other
        if mode == "audit raises":
            del sys.modules[name]
            raise KeyError("audit")

    def find(key, importer):
        if key != name:
            return old_load(key, importer)
        events.append(("load", sys.modules.get(name, missing)))
        if mode == "blocked":
            return old_load(key, importer)
        if mode == "loader raises":
            sys.modules[name] = None
            raise ImportError("raised by loader")
        if mode == "loader returns key":
            return key
        if mode == "loader returns None":
            return None
        return sys.modules[name]

    mode = "cached"
    try:
        direct_audit = audit
        bootstrap._find_and_load = find
        bootstrap._lock_unlock_module = wait
        key = Key(name)
        sys.modules[key] = key
        before = sys.getrefcount(key)
        result = top(key)
        assert result is key and sys.getrefcount(key) == before + 1
        del result
        assert sys.getrefcount(key) == before
        assert events == ["spec", "flag", "truth", "wait"]
        del sys.modules[key]

        # A callback while releasing the old candidate runs before both
        # the audit and the loader. The audit can also supply a result.
        for mode in ("retire installs", "audit installs", "loader raises"):
            events.clear()
            if mode == "audit installs":
                assert top(name) is other
                assert events == [("audit", missing), ("load", other)]
            else:
                sys.modules[name] = Candidate()
                if mode == "retire installs":
                    assert top(name) is fresh
                    seen = fresh
                else:
                    expect(ImportError, top, name)
                    assert sys.modules[name] is None
                    seen = missing
                assert events == [
                    "remove", "drop flag", "drop spec", "retire", ("audit", seen), ("load", seen)
                ]
            del sys.modules[name]

        mode = "audit raises"
        events.clear()
        sys.modules[name] = Candidate()
        current = weakref.ref(sys.modules[name])
        expect(KeyError, top, name)
        assert events == [
            "drop flag", ("drop spec", True), "wait", "drop waiter", "retire", ("audit", fresh)
        ]
        assert name not in sys.modules

        # A hashing failure while confirming an
        # existing candidate propagates without any audit or retry.
        mode = "recheck error"
        events.clear()
        failed = SecondError(name)
        observed = []
        sys.modules[name] = Dropped()
        try:
            # Raw argument pointers avoid an extra ctypes.py_object loan.
            objects(id(failed), None, None, None, 0)
        except KeyError as exc:
            assert exc.args == ("second lookup",)
            # The traceback still owns the failing __hash__ frame. The
            # importer's extra name root was gone at candidate retirement.
            assert observed == [sys.getrefcount(failed)]
        else:
            raise AssertionError("expected second lookup to fail")
        assert events == ["second lookup", "retire"]

        mode = "loader returns key"
        events.clear()
        before = sys.getrefcount(key)
        result = top(key)
        assert result is key and sys.getrefcount(key) == before + 1
        del result
        assert sys.getrefcount(key) == before
        assert events == [("audit", missing), ("load", missing)]

        mode = "blocked"
        events.clear()
        sys.modules[name] = None
        expect(ModuleNotFoundError, top, name)
        assert events == [("audit", None), ("load", None)]

        mode = "loader returns None"
        events.clear()
        assert top(name) is None
        assert events == [("audit", None), ("load", None)]
    finally:
        direct_audit = None
        bootstrap._find_and_load = old_load
        bootstrap._lock_unlock_module = previous_wait
        sys.modules.pop(name, None)


check_direct()


def check_byte_clients():
    name = "_snakeeyes_direct"
    data = name.encode()
    malformed = b"\xff"
    assert name not in sys.modules
    saved = codecs.lookup_error("strict")
    decoded = []
    events = []
    fresh = object()
    call = lib.client_top_bytes
    call.argtypes = (c.c_char_p,)
    call.restype = c.py_object
    inspect = lib.inspect_import_indicator
    inspect.argtypes = (c.c_char_p, c.c_void_p, c.POINTER(c.c_int))
    inspect.restype = c.c_int

    def check(data, error=None):
        observed = c.c_int(-1)
        if error is not None:
            expect(error, inspect, data, id(error), observed)
        else:
            assert inspect(data, None, observed) == 0
        assert observed.value == 1

    def repair(exc):
        assert isinstance(exc, UnicodeDecodeError)
        events.append("decode")
        sys.modules[name] = fresh
        return name, exc.end

    observed_refs = []

    def expired(ref):
        events.append(("expired", ref() is None, ref.__callback__ is None,
                       sys.modules.get(name) is fresh))

    class Returned:
        def __del__(self):
            # Only the list and getrefcount argument still own the
            # decoded name, which was released before this finalizer.
            events.append(("finalize", sys.getrefcount(decoded[0]), observed_refs[0]() is self))
            sys.modules[name] = fresh

    def find(key, importer):
        if key != name:
            return old_load(key, importer)
        decoded.append(key)
        if mode == "alias":
            return key
        if mode == "fail":
            raise ImportError("load failed")
        result = Returned()
        observed_refs.append(weakref.ref(result, expired))
        return result

    try:
        check(malformed, UnicodeDecodeError)
        codecs.register_error("strict", repair)
        check(malformed)
        assert events == ["decode"]
        assert sys.modules.pop(name) is fresh
        codecs.register_error("strict", saved)

        bootstrap._find_and_load = find
        mode = "alias"
        result = call(data)
        assert result is decoded[0]
        assert sys.getrefcount(decoded[0]) == 3
        del result
        assert sys.getrefcount(decoded[0]) == 2
        decoded.clear()
        check(data)
        assert sys.getrefcount(decoded[0]) == 2

        mode = "fail"
        decoded.clear()
        check(data, ImportError)
        assert sys.getrefcount(decoded[0]) == 2

        mode = "close"
        decoded.clear()
        check(data)
        assert events == ["decode", ("finalize", 2, True), ("expired", True, True, True)]
        assert len(observed_refs) == 1 and observed_refs[0]() is None
        assert sys.modules[name] is fresh
    finally:
        bootstrap._find_and_load = old_load
        codecs.register_error("strict", saved)
        sys.modules.pop(name, None)


check_byte_clients()


def check_repeat_import():
    name = "_snakeeyes_direct"
    data = name.encode()
    assert name not in sys.modules
    repeat = lib.client_repeat_import
    repeat.argtypes = (c.c_char_p,)
    repeat.restype = c.py_object
    events = []
    saved = []
    observers = []

    def expired(ref):
        events.append(("expired", ref() is None, ref.__callback__ is None,
                       name not in sys.modules))

    class Rescued:
        def __del__(self):
            events.append(("rescue", observers[0]() is self, name not in sys.modules))
            sys.modules[saved.pop()] = self

        @property
        def __spec__(self):
            events.append(("probe", sys.modules[name] is self))
            raise AttributeError("__spec__")

    def find(key, importer):
        if key != name:
            return old_load(key, importer)
        events.append("load")
        if mode == "rescue":
            saved.append(key)
            result = Rescued()
            observers.append(weakref.ref(result, expired))
            return result
        if mode == "fail" or len(events) == 2:
            raise ImportError("load failed")
        return object()

    try:
        bootstrap._find_and_load = find
        mode = "fail"
        expect(ImportError, repeat, data)
        assert events == ["load"]
        events.clear()
        mode = "second"
        expect(ImportError, repeat, data)
        assert events == ["load", "load"]

        mode = "rescue"
        events.clear()
        value = repeat(data)
        assert value is sys.modules[name] is observers[0]()
        assert not saved
        before = ["load", ("rescue", True, True), ("probe", True)]
        assert events == before
        del value
        assert observers[0]() is sys.modules[name]
        assert events == before
        del sys.modules[name]
        assert observers[0]() is None
        assert events == before + [("expired", True, True, True)]
    finally:
        bootstrap._find_and_load = old_load
        sys.modules.pop(name, None)


check_repeat_import()
