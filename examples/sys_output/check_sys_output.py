"""Stream selection, marker reuse, raw fallback and exception restoration."""

import ctypes as c
import os
import sys
from contextlib import contextmanager, redirect_stderr, redirect_stdout
from tempfile import TemporaryFile

lib = c.PyDLL(sys.argv[1])
inspect = lib.inspect_pending
inspect.argtypes = (c.c_void_p, c.c_char_p, c.c_char_p, c.py_object)
inspect.restype = c.py_object
saved = RuntimeError("outer")
marker = "... truncated"
flush = c.CDLL(None).fflush
flush.argtypes = (c.c_void_p,)


@contextmanager
def capture(fd):
    # The fallback bypasses sys.stdout/stderr and goes straight to FILE *.
    flush(None)
    previous = os.dup(fd)
    try:
        with TemporaryFile() as dst:
            os.dup2(dst.fileno(), fd)
            yield dst
    finally:
        os.dup2(previous, fd)
        os.close(previous)


def raw(dst):
    flush(None)
    dst.seek(0)
    return dst.read()


def client(name):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = (c.c_char_p, c.c_char_p)
    fn.restype = None
    return fn


class Stream:
    def __init__(self, redirect=None, failures=()):
        self.records = []
        self.redirect = redirect
        self.failures = failures

    def write(self, text):
        assert sys.exception() is None
        self.records.append(text)
        if self.redirect:
            name, target = self.redirect
            setattr(sys, name, target)
        if len(self.records) in self.failures:
            raise LookupError("stream failed")
        return object()


for name, redirect, fd in [
    ("stdout", redirect_stdout, 1),
    ("stderr", redirect_stderr, 2),
]:
    write = client("write_" + name)
    fmt = client("format_" + name)
    stream = Stream()
    with redirect(stream):
        write(b"%% %.004s %%", "🐍abc".encode())
        write(b"%s", b"A" * 1000)
        assert inspect(fmt, b"[%s]", b"B" * 1001, saved) is saved
        fmt(b"%% %.3s", b"\xf0\x9f\x90\x8d")
        fmt(b"%s", b"\xed\xa0\xa0\xc2A")
    assert stream.records == ["% 🐍 %", "A" * 1000, "[" + "B" * 1001 + "]", "% �", "����A"]

    # Redirection in the callback cannot move the marker to a new stream.
    for failures in [(), (1,), (2,), (1, 2)]:
        second = Stream()
        first = Stream((name, second), failures)
        with redirect(first), capture(fd) as dst:
            assert inspect(write, b"%s", b"C" * 1001, saved) is saved
            expected = (b"C" * 1000 if 1 in failures else b"")
            assert raw(dst) == expected + (marker.encode() if 2 in failures else b"")
            fmt(b"%s", b"next")
        assert first.records == ["C" * 1000, marker]
        assert second.records == ["next"]

    # A split UTF-8 character makes the first write fail its strict
    # decode. The ASCII marker is still written through the Python file.
    split = b"X" * 999 + "é".encode()
    with redirect(Stream()) as stream, capture(fd) as dst:
        assert inspect(write, b"%s", split, saved) is saved
        assert raw(dst) == split[:1000]
    assert stream.records == [marker]

    for missing in (False, True):
        with redirect(None), capture(fd) as dst:
            if missing:
                delattr(sys, name)
            assert inspect(write, b"%s", b"bad\xff", saved) is saved
            assert inspect(fmt, b"[%s]", b"bad\xff", saved) is saved
            assert raw(dst) == b"bad\xff" + "[bad�]".encode()

    with redirect(Stream(failures=(1,))) as stream, capture(fd) as dst:
        assert inspect(fmt, b"%s", b"\xff", saved) is saved
        assert raw(dst) == "�".encode()
    assert stream.records == ["�"]


# The composed client does a fresh lookup for its second operation.
mirror = client("mirror")
new = Stream()
with redirect_stderr(Stream()) as original, redirect_stdout(Stream(("stderr", new))) as out:
    assert inspect(mirror, b"%s", b"D" * 1100, saved) is saved
assert original.records == []
assert out.records == ["D" * 1000, marker]
assert new.records == ["D" * 1100]
