"""Check exception routing, hook failures and the separate process-exit cases."""

import contextlib
import ctypes as c
import io
import subprocess
import sys
import traceback


lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p


def bind(name, result, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f


display = bind("client_display", None, ptr, c.py_object, ptr)
exception = bind("client_exception", None, c.py_object)
show = bind("inspect_print", None, c.py_object)
show_ex = bind("inspect_print_ex", None, c.py_object, c.c_int)
unraisable = bind("inspect_unraisable", None, c.py_object, ptr)
confirm = bind("inspect_confirm", c.c_int, c.py_object, ptr)


def exit_hook(*args):
    raise SystemExit(31)


# Install permanent audit hooks only in an isolated child interpreter.
if len(sys.argv) > 2:
    if sys.argv[2] == "original":
        show(SystemExit(29))
        raise AssertionError("returned from SystemExit")
    if sys.argv[2] == "secondary":
        sys.excepthook = exit_hook
        show(RuntimeError("original"))
        raise AssertionError("returned from SystemExit in sys.excepthook")
    assert sys.argv[2] == "audit"
    events = []
    sys.excepthook = lambda *args: events.append(("show", args[1]))
    sys.unraisablehook = lambda args: events.append(("ignored", args.exc_value))

    def audit(event, args):
        if event == "sys.excepthook":
            raise args[2]

    sys.addaudithook(audit)
    show(RuntimeError("skip"))
    assert events == []
    problem = ValueError("continue")
    show(problem)
    assert events == [("ignored", problem), ("show", problem)]
    sys.exit(0)

for case, expected in (("original", 29), ("secondary", 31), ("audit", 0)):
    result = subprocess.run([sys.executable, "-I", __file__, sys.argv[1], case])
    assert result.returncode == expected, (case, result.returncode)


def make_trace():
    try:
        raise ValueError
    except ValueError as exc:
        return exc.__traceback__


tb = make_trace()
exc = LookupError("display")
exc.add_note("note")
with contextlib.redirect_stderr(None):
    display(None, exc, id(tb))
    assert exc.__traceback__ is None

with contextlib.redirect_stderr(io.StringIO()) as stream:
    display(id(ValueError), exc, id(tb))
    assert exc.__traceback__ is tb
    another = make_trace()
    display(None, exc, id(another))
    assert exc.__traceback__ is tb
    exception(exc)
    assert stream.getvalue().count("LookupError: display") == 3
    assert "note" in stream.getvalue()


def fail(*args):
    raise RuntimeError("broken hook")


saved_helper = traceback._print_exception_bltin
try:
    traceback._print_exception_bltin = fail
    with contextlib.redirect_stderr(io.StringIO()) as stream:
        exception(exc)
        assert "LookupError: display" in stream.getvalue()
finally:
    traceback._print_exception_bltin = saved_helper

missing = object()
names = ("last_exc", "last_value", "last_type", "last_traceback", "excepthook", "unraisablehook")
saved = {name: getattr(sys, name, missing) for name in names}
try:
    seen = []
    sys.unraisablehook = seen.append
    subject = object()
    unraisable(exc, id(subject))
    args, = seen
    assert args.exc_value is exc and args.exc_type is LookupError
    assert args.exc_traceback is tb and args.err_msg is None and args.object is subject
    fresh = KeyError("new")
    assert confirm(fresh, None) == 1
    assert seen[-1].exc_value is fresh and seen[-1].object is None
    assert seen[-1].exc_traceback is fresh.__traceback__ is not None
    sys.unraisablehook = fail
    with contextlib.redirect_stderr(io.StringIO()) as stream:
        assert confirm(exc, id(subject)) == 1
        assert "broken hook" in stream.getvalue()

    seen.clear()
    sys.excepthook = lambda *args: seen.append(args)
    sys.last_exc = None
    show_ex(exc, 0)
    assert sys.last_exc is None and seen == [(LookupError, exc, tb)]
    show_ex(exc, -1)
    assert sys.last_exc is sys.last_value is exc
    assert sys.last_type is LookupError and sys.last_traceback is tb
    show(fresh)
    assert sys.last_exc is fresh

    sys.excepthook = fail
    with contextlib.redirect_stderr(io.StringIO()) as stream:
        show_ex(exc, 0)
        output = stream.getvalue()
        assert output.index("RuntimeError: broken hook") < output.index("LookupError: display")
    del sys.excepthook
    with contextlib.redirect_stderr(io.StringIO()) as stream:
        show_ex(exc, 0)
        assert "sys.excepthook is missing" in stream.getvalue()
finally:
    for name, original in saved.items():
        if original is missing:
            if hasattr(sys, name):
                delattr(sys, name)
        else:
            setattr(sys, name, original)
