"""Exercise missing results, borrowed inputs, ownership, and error policies."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None
failure = RuntimeError("lookup failed")
marker = object()
events = []


class Temporary:
    def __del__(self):
        events.append("released")


class Source:
    def lookup(self, key, missing):
        if key == "found":
            return marker
        if key == "none":
            return None
        if key == "temporary":
            return Temporary()
        if key == "failure":
            raise failure
        if key == "wrong":
            raise KeyError(key) if missing is AttributeError else AttributeError(key)
        raise missing(key)

    def __getattr__(self, key):
        return self.lookup(key, AttributeError)

    def __getitem__(self, key):
        return self.lookup(key, KeyError)


obj = Source()


def function(name, result_type):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [ctypes.py_object, ctypes.py_object]
    fn.restype = result_type
    return fn


def raises(fn, key, expected):
    try:
        fn(obj, key)
    except expected as exc:
        if expected is RuntimeError:
            assert exc is failure
    else:
        raise AssertionError("expected a lookup error")


for kind, missing, other in (("attr", AttributeError, KeyError), ("item", KeyError, AttributeError)):
    get = function(kind, ctypes.c_void_p)
    optional = function("optional_" + kind, ctypes.c_void_p)
    checked = function("has_" + kind + "_checked", ctypes.c_int)
    legacy = function("has_" + kind, ctypes.c_int)

    for fn in (get, optional):
        before = sys.getrefcount(marker)
        ptr = fn(obj, "found")
        assert ptr == id(marker) and sys.getrefcount(marker) == before + 1
        decref(ptr)
        assert sys.getrefcount(marker) == before
        ptr = fn(obj, "none")
        assert ptr == id(None)
        decref(ptr)

    raises(get, "missing", missing)
    assert optional(obj, "missing") is None
    for fn in (checked, legacy):
        assert fn(obj, "missing") == 0
        assert fn(obj, "none") == 1
        events.clear()
        assert fn(obj, "temporary") == 1
        assert events == ["released"]

    for fn in (get, optional, checked):
        raises(fn, "failure", RuntimeError)
        raises(fn, "wrong", other)

    reported = []
    old_hook = sys.unraisablehook
    try:
        sys.unraisablehook = lambda report: reported.append(report.exc_value)
        assert legacy(obj, "failure") == 0
        assert reported == [failure]
    finally:
        sys.unraisablehook = old_hook
