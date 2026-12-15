"""Formatted exceptions, constructor reentry, warning categories and sources."""

import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
raw = c.c_char_p
obj = c.py_object
ptr = c.c_void_p


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


format_error = bind("client_format", ptr, obj, raw, raw)
format_list = bind("inspect_list", ptr, obj, raw, raw)
capture = bind("client_capture", obj, obj, raw, raw)
replace = bind("inspect_replace", obj, obj, obj, raw, raw)
warn = bind("client_warn", c.c_int, ptr, c.c_ssize_t, raw, raw)
resource = bind("client_resource", c.c_int, ptr, c.c_ssize_t, raw, raw)
warning_error = bind("inspect_warning", obj, raw, raw)


def raised(kind, fn, *args):
    try:
        fn(*args)
    except kind as exc:
        assert type(exc) is kind
        return exc
    raise AssertionError(f"expected {kind.__name__}")


for fn in (format_error, format_list):
    err = raised(ValueError, fn, ValueError, b"%%%.2s", "🐍".encode())
    assert err.args == ("%�",)
    assert raised(KeyError, fn, KeyError, b"%.0s", b"xyz").args == ("",)
    err = raised(SystemError, fn, object(), b"%s", b"x")
    assert "not a BaseException subclass" in str(err)


events = []


class Old(Exception):
    def __del__(self):
        events.append("cleared")


class New(Exception):
    def __init__(self, message):
        events.append(("constructed", message))
        super().__init__(message)


class Broken(Exception):
    def __init__(self, message):
        raise LookupError(message)


class BadClass:
    def __repr__(self):
        raise ArithmeticError("cannot render")


assert type(capture(BadClass(), b"%s", b"ignored")) is ArithmeticError
err = capture(Broken, b"<%s>", b"value")
assert type(err) is LookupError and err.args == ("<value>",)
assert any("Normalization failed" in note for note in err.__notes__)
try:
    raise IndexError("handled")
except IndexError as handled:
    err = replace(Old, New, b"[%s]", b"\xff")
    assert err.__context__ is handled and sys.exception() is handled
assert type(err) is New and events == ["cleared", ("constructed", "[�]")]

with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("always")
    line = sys._getframe().f_lineno + 1
    assert warn(None, 1, b"<%.1s>", "é".encode()) == 0
    assert log[-1].category is RuntimeWarning and log[-1].message.args == ("<�>",)
    assert log[-1].lineno == line and log[-1].filename == __file__
    assert warn(id(UserWarning), 1000, b"%s", b"outside") == 0
    assert log[-1].category is UserWarning and log[-1].filename == "<sys>"
    assert warning_error(b"%s", b"message") is None
    source = object()
    for handle, expected in [(None, None), (id(None), None), (id(source), source)]:
        assert resource(handle, 1, b"open %% %s", b"file") == 0
        assert log[-1].source is expected and log[-1].category is ResourceWarning
        assert log[-1].message.args == ("open % file",)

with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("error")
    assert type(warning_error(b"%.0s", b"zzz")) is RuntimeWarning
    raised(ResourceWarning, resource, id(source), 1, b"%s", b"leak")
    raised(UserWarning, warn, id(UserWarning), 1, b"%s", b"error")
    assert not log


class Category(Warning):
    def __init__(self, text):
        events.append(("warning", text))
        super().__init__(text)


def broken_display(*args, **kwargs):
    raise OSError("display failed")


with warnings.catch_warnings():
    warnings.simplefilter("ignore")
    assert warn(id(Category), 1, b"%s", b"quiet") == 0
    assert events[-1] == ("warning", "quiet")
    warnings.simplefilter("always")
    warnings.showwarning = broken_display
    assert type(warning_error(b"%s", b"error")) is OSError
    raised(OSError, resource, id(source), 1, b"%s", b"warn")
