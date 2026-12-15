"""Observe suspended frames, traceback insertion and printing callbacks."""

import ctypes as c
import io
import sys
import types


lib = c.PyDLL(sys.argv[1])


def bind(name, result, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f


code = bind("client_code", c.py_object, c.py_object)
line = bind("client_line", c.c_int, c.py_object)
here = bind("inspect_here", c.py_object, c.py_object, c.py_object)
capture = bind("inspect_capture", c.py_object, c.py_object, c.py_object)
display = bind("client_print", c.c_int, c.c_void_p, c.py_object)


def suspended():
    yield "paused"


generator = suspended()
next(generator)
frame = generator.gi_frame
assert code(frame) is suspended.__code__
assert line(frame) == frame.f_lineno

error = ValueError("test")
assert error.__traceback__ is None
assert here(error, frame) is error
first = error.__traceback__
assert first.tb_frame is frame and first.tb_next is None
assert first.tb_lasti == frame.f_lasti and first.tb_lineno == frame.f_lineno
assert capture(error, frame) is error
second = error.__traceback__
assert second is not first and second.tb_next is first and second.tb_frame is frame

assert display(None, object()) == 0


def build(*lines):
    tb = None
    for n in reversed(lines):
        tb = types.TracebackType(tb, frame, frame.f_lasti, n)
    return tb


def rendered(tb):
    target = io.StringIO()
    assert display(id(tb), target) == 0
    return target.getvalue()


n = frame.f_lineno
sentinel = object()
saved = getattr(sys, "tracebacklimit", sentinel)
try:
    tb = build(n - 1, n, n + 1)
    sys.tracebacklimit = 0
    assert rendered(tb) == ""
    sys.tracebacklimit = -2**100
    assert rendered(tb) == ""
    sys.tracebacklimit = 2
    printed = rendered(tb)
    assert printed.startswith("Traceback (most recent call last):\n")
    assert printed.count("  File ") == 2
    assert f"line {n - 1}, in suspended" not in printed
    assert f"line {n}, in suspended" in printed
    assert f"line {n + 1}, in suspended" in printed
    sys.tracebacklimit = object()
    assert rendered(tb).count("  File ") == 3
    sys.tracebacklimit = 2**100
    repeated = rendered(build(*([n] * 5)))
    assert repeated.count("  File ") == 3
    assert repeated.endswith("  [Previous line repeated 2 more times]\n")
    repeated = rendered(build(*([n] * 4), n + 1))
    assert repeated.count("  File ") == 4
    assert "  [Previous line repeated 1 more time]\n" in repeated

    class Shorten(io.StringIO):
        def write(self, value):
            if value.startswith("  File "):
                tb.tb_next = None
            return super().write(value)

    stream = Shorten()
    assert display(id(tb), stream) == 0
    assert stream.getvalue().count("  File ") == 1

    class Broken(io.StringIO):
        def write(self, value):
            raise RuntimeError("failed on header")

    try:
        display(id(tb), Broken())
    except RuntimeError as exc:
        assert str(exc) == "failed on header"
    else:
        raise AssertionError("write failure did not propagate")

    class BrokenSource(io.StringIO):
        def __init__(self, failure):
            super().__init__()
            self.failure = failure
            self.hits = 0

        def write(self, value):
            if value.lstrip().startswith("yield"):
                self.hits += 1
                raise self.failure
            return super().write(value)

    stream = BrokenSource(ValueError)
    assert display(id(first), stream) == 0 and stream.hits == 1
    stream = BrokenSource(KeyboardInterrupt)
    try:
        display(id(first), stream)
    except KeyboardInterrupt:
        assert stream.hits == 1
    else:
        raise AssertionError("interrupt during source display was lost")
finally:
    if saved is sentinel:
        del sys.tracebacklimit
    else:
        sys.tracebacklimit = saved
    generator.close()
