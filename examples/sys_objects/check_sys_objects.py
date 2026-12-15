"""System dictionary operations, preserved errors and warning-list cleanup."""

import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


get = bind("client_get", c.c_void_p, c.c_char_p)
put = bind("client_set", c.c_int, c.c_char_p, c.c_void_p)
hold = bind("client_hold", c.py_object, c.c_char_p)
opts = bind("client_xoptions", c.c_void_p)
acquire = bind("client_hold_options", c.py_object)
reset = bind("client_reset", None)
pending = bind("inspect_pending", c.py_object, c.c_char_p, c.py_object)

key = "_snakeeyes_sys_λ"
raw = key.encode()
assert key not in vars(sys)
old_warn = sys.warnoptions
old_x = sys._xoptions
old_hook = sys.unraisablehook
reported = []
error = ValueError("saved")
value = object()


def observe(data):
    reported.append((data.err_msg, data.exc_type))


def expect(exc, fn, *args):
    try:
        fn(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


class Collision:
    def __init__(self, text):
        self.text = text

    def __hash__(self):
        return hash(self.text)

    def __eq__(self, other):
        if other == self.text:
            raise LookupError("collision")
        return False


try:
    sys.unraisablehook = observe
    assert get(raw) is None
    assert pending(raw, error) is error
    assert put(raw, id(value)) == 0
    assert get(raw) == id(value) and hold(raw) is value
    assert pending(raw, error) is error
    assert put(raw, id(None)) == 0 and get(raw) == id(None)
    assert put(raw, None) == 0 and put(raw, None) == 0
    assert key not in vars(sys)
    assert pending(b"\xff", error) is error
    assert reported == [("Exception ignored in PySys_GetObject()", UnicodeDecodeError)]
    expect(UnicodeDecodeError, put, b"\xff", None)
    collision = Collision(key)
    vars(sys)[collision] = 1
    try:
        assert get(raw) is None
        assert reported[-1] == ("Exception ignored in PySys_GetObject()", LookupError)
        expect(LookupError, put, raw, id(value))
        expect(LookupError, put, raw, None)
    finally:
        del vars(sys)[collision]

    assert opts() == id(old_x) and acquire() is old_x
    del sys._xoptions
    assert acquire() is sys._xoptions and sys._xoptions == {}

    class Options(dict):
        pass

    sys._xoptions = Options()
    assert acquire() is sys._xoptions
    retained = []
    replacement = {"new": 1}

    class ChangeOnDrop:
        def __del__(self):
            retained.append(sys._xoptions)
            sys._xoptions = replacement

    sys._xoptions = ChangeOnDrop()
    selected = acquire()
    assert selected is retained[0] and sys._xoptions is replacement

    original_filters = warnings.filters[:]
    sys.warnoptions = 1
    reset()
    assert sys.warnoptions == 1
    del sys.warnoptions
    reset()
    assert not hasattr(sys, "warnoptions")

    bad = Collision("warnoptions")
    vars(sys)[bad] = 1
    try:
        reset()  # A failing dictionary lookup is cleared.
    finally:
        del vars(sys)[bad]

    releases = []

    class Finalizer:
        def __init__(self, name):
            self.name = name

        def __del__(self):
            releases.append((self.name, list(sys.warnoptions)))
            sys.warnoptions.append(self.name)

    class WarnOptions(list):
        def __delitem__(self, key):
            raise AssertionError("expected direct list storage")

    sys.warnoptions = old = WarnOptions([Finalizer("a"), Finalizer("b")])
    reset()
    assert old is sys.warnoptions and old == ["b", "a"]
    assert releases == [("b", []), ("a", ["b"])]
    assert warnings.filters == original_filters
finally:
    vars(sys).pop(key, None)
    sys.warnoptions = old_warn
    sys._xoptions = old_x
    sys.unraisablehook = old_hook
