"""Warning actions, suppression keys and callback behavior on CPython 3.13."""

import ctypes as c
import os
import sys
import warnings


lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
raw = c.c_char_p


def bind(name, result, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f


warn = bind("client_warn", c.c_int, ptr, raw, c.c_ssize_t)
explicit = bind("client_explicit", c.c_int, ptr, raw, raw, c.c_int, raw, ptr)
capture = bind("inspect_capture", c.py_object, raw)


def raised(kind, f, *args):
    try:
        f(*args)
    except kind as exc:
        assert type(exc) is kind
        return exc
    raise AssertionError(f"expected {kind.__name__}")


with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("always")
    line = sys._getframe().f_lineno + 1
    assert warn(None, b"implicit", 1) == 0
    assert log[-1].category is RuntimeWarning
    assert log[-1].filename == __file__ and log[-1].lineno == line
    assert warn(id(UserWarning), b"outside", 1000) == 0
    assert log[-1].filename == "<sys>" and log[-1].lineno == 0
    assert capture(b"ordinary") is None
    assert log[-1].category is RuntimeWarning and str(log[-1].message) == "ordinary"

    reg = {}
    filename = b"pkg/\xffname.py"
    assert explicit(None, b"message", filename, 7, None, id(reg)) == 0
    assert log[-1].filename == os.fsdecode(filename)
    assert log[-1].lineno == 7 and log[-1].category is RuntimeWarning
    assert set(reg) == {"version"}

    warnings.simplefilter("error")
    assert type(capture(b"promoted")) is RuntimeWarning
    assert type(capture(b"\xff")) is UnicodeDecodeError
    raised(UserWarning, warn, id(UserWarning), b"error", 1)
    raised(UnicodeDecodeError, explicit, None, b"valid", b"data.py", 1, b"\xff", None)
    raised(TypeError, explicit, None, b"valid", b"data.py", 1, None, id(log))

with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("always")
    warnings.filterwarnings("ignore", module=r"^pkg/name$")
    assert explicit(None, b"hidden", b"pkg/name.py", 5, None, None) == 0
    assert not log
    assert explicit(None, b"shown", b"pkg/name.py", 5, b"elsewhere", None) == 0
    assert len(log) == 1

for action, count in (("default", 2), ("once", 1), ("module", 1), ("ignore", 0), ("always", 3)):
    reg = {}
    with warnings.catch_warnings(record=True) as log:
        warnings.simplefilter(action)
        for n in (12, 12, 13):
            assert explicit(None, b"key", b"sample.py", n, None, id(reg)) == 0
        assert len(log) == count
        if action in ("once", "module"):
            assert reg[("key", RuntimeWarning)] is True
            assert reg[("key", RuntimeWarning, 13)] is True
        if action in ("ignore", "always"):
            assert set(reg) == {"version"}
        # A filter change invalidates any cached decision before lookup.
        warnings.simplefilter("error")
        raised(RuntimeWarning, explicit, None, b"key", b"sample.py", 12, None, id(reg))

calls = []


class Custom(Warning):
    def __init__(self, message):
        calls.append(message)


class Broken(Warning):
    def __init__(self, message):
        raise LookupError("cannot create")


with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("ignore")
    assert warn(id(Custom), b"still constructed", 1) == 0
    assert calls == ["still constructed"] and not log
    raised(LookupError, warn, id(Broken), b"hidden", 1)


def broken_hook(*args, **kwargs):
    raise ValueError("hook")


with warnings.catch_warnings():
    warnings.simplefilter("always")
    warnings.showwarning = broken_hook
    assert type(capture(b"show")) is ValueError
