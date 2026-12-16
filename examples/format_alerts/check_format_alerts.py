"""Error and warning formatting with reentrant object conversions."""

import ctypes as c
import sys
import warnings


lib = c.PyDLL(sys.argv[1])
obj = c.py_object
raw = c.c_char_p
ptr = c.c_void_p
size = c.c_ssize_t


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


one = bind("client_one", ptr, obj, raw, obj)
fields = bind("client_fields", ptr, obj, raw, obj, obj, size)
capture = bind("client_capture", obj, obj, raw, obj)
repeat = bind("inspect_repeat", obj, obj, raw, obj, size)
replace = bind("inspect_replace", obj, obj, obj, raw, obj)
warn = bind("client_warning", c.c_int, ptr, size, raw, obj)
warn_fields = bind("client_warning_fields", c.c_int, ptr, size, raw, obj, obj, size)
resource = bind("client_resource", c.c_int, ptr, size, raw, obj)
events = []


def raised(kind, fn, *args):
    try:
        fn(*args)
    except kind as exc:
        assert type(exc) is kind
        return exc
    raise AssertionError(f"expected {kind.__name__}")


class Old(Exception):
    def __del__(self):
        events.append("cleared")


class New(Exception):
    def __init__(self, message):
        events.append(("constructed", message))
        super().__init__(message)


class Temp(str):
    def __del__(self):
        events.append("release")


class Receiver:
    fail = False

    def __repr__(self):
        events.append("repr")
        if self.fail:
            self.fail = False
            raise LookupError("rendering failed")
        return Temp("R")

    def __str__(self):
        events.append("str")
        return "S"


item = Receiver()
item.fail = True
try:
    raise OSError("handled")
except OSError as handled:
    err = replace(Old, New, b"%R", item)
    assert type(err) is LookupError and err.__context__ is handled
    assert sys.exception() is handled
assert events == ["cleared", "repr"]
events.clear()
err = replace(Old, New, b"<%R>", item)
assert type(err) is New and err.args == ("<R>",)
assert events == ["cleared", "repr", "release", ("constructed", "<R>")]
events.clear()
assert raised(New, fields, New, b"%R:%S at %zd", item, item, -7).args == ("R:S at -7",)
assert events == ["repr", "release", "str", ("constructed", "R:S at -7")]
events.clear()
item.fail = True
first, second = repeat(New, b"%R:%S at %zd", item, -(2**63))
assert type(first) is LookupError and type(second) is New
assert second.args == ("R:S at -9223372036854775808",)
assert events == ["repr", "repr", "release", "str", ("constructed", second.args[0])]
assert raised(ValueError, one, ValueError, b"%#T", item).args == ("Receiver",)
Receiver.__module__ = "sample"
assert raised(ValueError, one, ValueError, b"%#T", item).args == ("sample:Receiver",)
assert capture(KeyError, b"%U", "a\0b").args == ("a\0b",)


class SelectError:
    def __repr__(self):
        warnings.simplefilter("error", RuntimeWarning)
        return "changed"


with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("ignore")
    exc = raised(RuntimeWarning, warn, None, 1, b"policy %R", SelectError())
    assert exc.args == ("policy changed",) and not log
    item.fail = True
    raised(LookupError, warn_fields, id(UserWarning), 1, b"%R:%S at %zd", item, item, 4)
    assert not log
    warnings.simplefilter("always")
    assert warn_fields(id(UserWarning), 1, b"%R:%S at %zd", item, item, 4) == 0
    assert log[-1].category is UserWarning and log[-1].message.args == ("R:S at 4",)
    source = object()
    assert resource(id(source), 1, b"open %S", item) == 0
    assert log[-1].category is ResourceWarning and log[-1].source is source
    assert log[-1].message.args == ("open S",)
    item.fail = True
    raised(LookupError, resource, id(source), 1, b"%R", item)
    assert len(log) == 2
