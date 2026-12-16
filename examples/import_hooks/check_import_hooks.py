"""Installed import functions, post-hook lookups and reload cleanup."""

import ctypes as c
import gc
import importlib
import sys
import types
import warnings
import weakref

lib = c.PyDLL(sys.argv[1])
invoke, raw = lib.client_import, lib.client_import_bytes
deprecated = lib.client_no_block
reload, again = lib.client_reload, lib.client_import_reload
for fn in (invoke, raw, deprecated, reload, again):
    fn.argtypes = (c.c_char_p if fn in (raw, deprecated) else c.py_object,)
    fn.restype = c.py_object


def expect(exc, fn, *args):
    try:
        fn(*args)
    except exc as err:
        return err.args
    raise AssertionError(f"expected {exc.__name__}")


def using(builtins, fn, arg):
    g = {"__builtins__": builtins, "fn": fn, "arg": arg}
    exec("answer = fn(arg)", g)
    return g["answer"]


assert invoke("sys") is sys and raw(b"sys") is sys
expect(UnicodeDecodeError, raw, b"\xff")
with warnings.catch_warnings(record=True) as observed:
    warnings.simplefilter("always", DeprecationWarning)
    assert deprecated(b"sys") is sys
    assert len(observed) == 1 and observed[0].category is DeprecationWarning
    warnings.simplefilter("error", DeprecationWarning)
    expect(DeprecationWarning, deprecated, b"\xff")

key = "_snakeeyes_import_hooks.child"
assert key not in sys.modules
calls = []
answer = object()


class InstallOnDrop:
    def __del__(self):
        sys.modules[key] = answer


def install(name, g, l, fromlist, level):
    assert name == key and g is l and g["arg"] in (key, key.encode())
    assert type(fromlist) is list and fromlist == [] and level == 0
    calls.append(name)
    return InstallOnDrop()


def empty(*args):
    return answer


def fail(*args):
    raise ValueError("hook failed")


class BrokenDict(dict):
    def __getitem__(self, key):
        raise RuntimeError("replaced by KeyError")


class BrokenObject:
    @property
    def __import__(self):
        raise ArithmeticError("attribute access")


class Temporary:
    pass


old_lib = importlib
try:
    assert using({"__import__": install}, invoke, key) is answer
    del sys.modules[key]
    assert using(types.SimpleNamespace(__import__=install), raw, key.encode()) is answer
    assert calls == [key, key]
    sys.modules[key] = None
    assert using({"__import__": empty}, invoke, key) is None
    del sys.modules[key]
    assert expect(KeyError, using, {"__import__": empty}, invoke, key) == (key,)
    assert expect(KeyError, using, BrokenDict(), invoke, key) == ("__import__",)
    expect(ArithmeticError, using, BrokenObject(), invoke, key)
    expect(ValueError, using, {"__import__": fail}, again, key)

    fake = types.SimpleNamespace(reload=lambda obj: obj)
    sys.modules["importlib"] = fake
    assert reload(answer) is answer
    assert using({"__import__": install}, again, key) is answer

    refs = []

    def create(*args):
        tmp = Temporary()
        refs.append(weakref.ref(tmp))
        sys.modules[key] = tmp

    def reject(obj):
        assert sys.modules.pop(key) is obj
        raise LookupError("reload failed")

    fake.reload = reject
    expect(LookupError, using, {"__import__": create}, again, key)
    gc.collect()
    assert refs[0]() is None

    def replace(name, *args):
        assert name == "importlib"
        sys.modules[name] = types.SimpleNamespace(reload=lambda obj: answer)

    del sys.modules["importlib"]
    assert using({"__import__": replace}, reload, object()) is answer
finally:
    sys.modules["importlib"] = old_lib
    sys.modules.pop(key, None)


# The hook result installs an entry. The temporary callable then replaces
# that entry during cleanup, before the initially empty list is released.
events = []
delivered = []
replacement = object()


class ListMember:
    def __del__(self):
        events.append("fromlist")


class Installer:
    def __del__(self):
        events.append("hook result")
        value = Temporary()
        delivered.append(weakref.ref(value))
        sys.modules[key] = value


class OneCall:
    def __call__(self, name, g, local, fromlist, level):
        assert g is local and name == key and level == 0 and fromlist == []
        events.append("call")
        fromlist.append(ListMember())
        return Installer()

    def __del__(self):
        events.append("callable")
        sys.modules[key] = replacement


class HookSupplier:
    @property
    def __import__(self):
        events.append("lookup")
        return OneCall()


for fn, arg in ((invoke, key), (raw, key.encode())):
    events.clear()
    delivered.clear()
    try:
        result = using(HookSupplier(), fn, arg)
        assert result is not None and delivered[0]() is result
        assert sys.modules[key] is replacement
        assert events == ["lookup", "call", "hook result", "callable", "fromlist"]
        del result
        assert delivered[0]() is None
    finally:
        sys.modules.pop(key, None)


# An object key is passed through to the hook and then to the module
# lookup. No string conversion occurs in this entry.
class BrokenName:
    def __hash__(self):
        events.append("hash")
        raise OverflowError("key lookup")


events.clear()
assert expect(OverflowError, using, {"__import__": empty}, invoke, BrokenName()) == ("key lookup",)
assert events == ["hash"]


class Namespace(dict):
    __hash__ = object.__hash__
    __eq__ = object.__eq__

    def __call__(self, name, g, local, fromlist, level):
        assert self is name is g is local and fromlist == [] and level == 0
        assert self["__builtins__"] is self["__import__"] is self
        sys.modules[name] = self
        return self


scope = Namespace(fn=invoke)
saved_scope = weakref.ref(scope)
scope.update(__builtins__=scope, __import__=scope, arg=scope)
try:
    exec("answer = fn(arg)", scope)
    assert scope["answer"] is sys.modules[scope] is scope
finally:
    sys.modules.pop(scope, None)
    scope.clear()
    del scope
gc.collect()
assert saved_scope() is None


# A replacement during __spec__ makes PyImport_GetModule retire both
# candidates. The high-level importlib fallback supplies the actual target.
reload_events = []


class OldLibrary:
    @property
    def __spec__(self):
        reload_events.append("inspect")
        sys.modules["importlib"] = replacement
        raise AttributeError("__spec__")

    def __del__(self):
        reload_events.append("retire")


class BadLibrary:
    @property
    def __spec__(self):
        reload_events.append("failed inspection")
        raise ArithmeticError("cannot inspect")


class SharedLibrary:
    def reload(self, obj):
        assert sys.modules.pop(key) is self is obj
        assert sys.modules.pop("importlib") is self
        reload_events.append("shared")
        return self


def fetch_library(name, *args):
    assert name == "importlib"
    reload_events.append("fallback")
    sys.modules[name] = types.SimpleNamespace(reload=lambda obj: obj)


def fetch_shared(name, *args):
    assert name == key
    shared = SharedLibrary()
    delivered.append(weakref.ref(shared))
    sys.modules[name] = sys.modules["importlib"] = shared


try:
    sys.modules["importlib"] = OldLibrary()
    assert using({"__import__": fetch_library}, reload, answer) is answer
    assert reload_events == ["inspect", "retire", "fallback"]

    reload_events.clear()
    sys.modules["importlib"] = None
    expect(AttributeError, using, {"__import__": fetch_library}, reload, answer)
    assert reload_events == []

    sys.modules["importlib"] = BadLibrary()
    expect(ArithmeticError, using, {"__import__": fetch_library}, reload, answer)
    assert reload_events == ["failed inspection"]

    reload_events.clear()
    delivered.clear()
    result = using({"__import__": fetch_shared}, again, key)
    assert result is not None and delivered[0]() is result
    assert reload_events == ["shared"]
    assert "importlib" not in sys.modules and key not in sys.modules
    del result
    assert delivered[0]() is None
finally:
    sys.modules["importlib"] = old_lib
    sys.modules.pop(key, None)


# PyImport_ImportModuleNoBlock warns before decoding the C string.
# Showing a warning can replace the hook in this very frame.
event_log = []
warning_text = (
    "PyImport_ImportModuleNoBlock() is deprecated and scheduled for "
    "removal in Python 3.15. Use PyImport_ImportModule() instead."
)


def install_original(name, *args):
    if name == "warnings":
        event_log.append("original:warnings")
        return warnings
    assert name == key
    event_log.append("original")
    sys.modules[name] = answer


def install_replacement(name, *args):
    if name == "warnings":
        event_log.append("replacement:warnings")
        return warnings
    assert name == key
    event_log.append("replacement")
    sys.modules[name] = replacement


dispatch = {"__import__": install_original}


def rebind(message, category, filename, lineno, file=None, line=None):
    assert category is DeprecationWarning and str(message) == warning_text
    event_log.append("warn")
    dispatch["__import__"] = install_replacement


def abort_warning(*args, **kw):
    event_log.append("abort")
    raise ArithmeticError("warning callback")


try:
    with warnings.catch_warnings():
        warnings.showwarning = rebind
        warnings.simplefilter("ignore", DeprecationWarning)
        assert using(dispatch, deprecated, key.encode()) is answer
        assert event_log == ["original"]
        del sys.modules[key]
        event_log.clear()

        warnings.simplefilter("always", DeprecationWarning)
        assert using(dispatch, deprecated, key.encode()) is replacement
        assert event_log == ["original:warnings", "warn", "replacement"]
        del sys.modules[key]
        event_log.clear()

        expect(UnicodeDecodeError, using, dispatch, deprecated, b"\xff")
        assert event_log == ["replacement:warnings", "warn"]
        event_log.clear()

        warnings.showwarning = abort_warning
        assert expect(ArithmeticError, using, dispatch, deprecated, b"\xff") == (
            "warning callback",
        )
        assert event_log == ["replacement:warnings", "abort"] and key not in sys.modules
        event_log.clear()

        def broken_import(name, *args):
            assert name == "warnings"
            event_log.append("locate")
            raise ValueError("warning import")

        dispatch["__import__"] = broken_import
        assert expect(ValueError, using, dispatch, deprecated, key.encode()) == (
            "warning import",
        )
        assert event_log == ["locate"] and key not in sys.modules
finally:
    sys.modules.pop(key, None)


# Take the Python-display path with a user-supplied warnings module.
# The nested import result and the lookup result can be the same object.
class WarningLibrary:
    def __getattr__(self, field):
        return getattr(warnings, field)

    @property
    def _showwarnmsg(self):
        event_log.append("getter")
        return self

    def __call__(self, notice):
        assert notice.category is DeprecationWarning
        assert str(notice.message) == warning_text
        event_log.append("display")
        dispatch["__import__"] = alias_import


class TemporaryDisplay:
    def __call__(self, notice):
        event_log.append("display")

    def __del__(self):
        event_log.append("retire")
        dispatch["__import__"] = install_replacement


class TemporaryLibrary(WarningLibrary):
    @property
    def _showwarnmsg(self):
        event_log.append("getter")
        return TemporaryDisplay()


class BrokenLibrary(WarningLibrary):
    @property
    def _showwarnmsg(self):
        event_log.append("getter")
        raise BufferError("warning getter")


def alias_import(name, *args):
    assert name == key
    event_log.append("alias")
    sys.modules[name] = sys.modules["warnings"]


def library_import(name, *args):
    assert name == "warnings"
    event_log.append("library")
    return sys.modules[name]


try:
    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        saved_warnings = sys.modules["warnings"]
        try:
            dispatch["__import__"] = library_import
            sys.modules["warnings"] = BrokenLibrary()
            event_log.clear()
            assert expect(BufferError, using, dispatch, deprecated, key.encode()) == (
                "warning getter",
            )
            assert event_log == ["library", "getter"] and key not in sys.modules

            sys.modules["warnings"] = TemporaryLibrary()
            event_log.clear()
            assert using(dispatch, deprecated, key.encode()) is replacement
            assert event_log == ["library", "getter", "display", "retire", "replacement"]
            del sys.modules[key]

            dispatch["__import__"] = library_import
            sys.modules["warnings"] = WarningLibrary()
            event_log.clear()
            result = using(dispatch, deprecated, key.encode())
            assert event_log == ["library", "getter", "display", "alias"]
            assert result is sys.modules["warnings"] is sys.modules.pop(key)
            alive = weakref.ref(result)
        finally:
            sys.modules["warnings"] = saved_warnings
        assert alive() is result
        del result
        assert alive() is None
finally:
    sys.modules.pop(key, None)
