"""Unicode stream output across reentry, suppression and C fallback."""

import ctypes as c
import os
import sys
from contextlib import contextmanager, redirect_stdout, redirect_stderr
from tempfile import TemporaryFile


lib = c.PyDLL(sys.argv[1])
fmt = c.c_char_p
obj = c.py_object
flush = c.CDLL(None).fflush
flush.argtypes = [c.c_void_p]


def bind(name, result, *args):
    call = getattr(lib, name)
    call.restype = result
    call.argtypes = args
    return call


capture = bind("inspect_capture", obj, fmt, obj, obj)
saved = RuntimeError("incoming")
events = []


@contextmanager
def raw_file(fd):
    flush(None)
    previous = os.dup(fd)
    try:
        with TemporaryFile() as dst:
            os.dup2(dst.fileno(), fd)
            yield dst
    finally:
        flush(None)
        os.dup2(previous, fd)
        os.close(previous)


def read(dst):
    flush(None)
    dst.seek(0)
    return dst.read()


class Temporary(str):
    def __del__(self):
        events.append("released repr")


class Receipt:
    def __del__(self):
        events.append("released result")


class File:
    def __init__(self, fail=False):
        self.fail = fail
        self.received = []

    def write(self, message):
        self.received.append(message)
        events.append("write")
        if self.fail:
            raise OSError("failed write")
        return Receipt()


class Renderer:
    def __init__(self, stream, replacement):
        self.stream = stream
        self.replacement = replacement

    def __repr__(self):
        events.append("repr")
        setattr(sys, self.stream, self.replacement)
        return Temporary("R")

    def __str__(self):
        events.append("str")
        return "S"


class Broken:
    def __repr__(self):
        events.append("failure")
        raise LookupError("failed rendering")


for channel, name, redirect, fd in [
    ("stdout", "out", redirect_stdout, 1),
    ("stderr", "err", redirect_stderr, 2),
]:
    single = bind("client_" + name, None, fmt, obj)
    fields = bind("client_" + name + "_fields", None, fmt, obj, obj, c.c_ssize_t)

    # The target is looked up after formatting, even when the first field
    # reenters Python and redirects the stream.
    old, redirected = File(), File()
    item = Renderer(channel, redirected)
    events.clear()
    with redirect(old):
        fields(b"%R:%S at %zd", item, item, -(2**63))
    assert old.received == []
    assert redirected.received == ["R:S at -9223372036854775808"]
    assert events == ["repr", "released repr", "str", "write", "released result"]

    # Python sees every code point. C fputs stops at the first NUL.
    fail = File(True)
    with redirect(fail), raw_file(fd) as dst:
        single(b"<%U>", "é\0🐍")
        assert read(dst) == "<é".encode()
    assert fail.received == ["<é\0🐍>"]

    # This conversion cannot produce a UTF-8 view under the strict
    # handler. A rendering failure skips both write attempts as well.
    events.clear()
    with redirect(None), raw_file(fd) as dst:
        single(b"%U", "\ud800")
        single(b"prefix%R", Broken())
        assert read(dst) == b""
    assert events == ["failure"]

    with redirect(None), raw_file(fd) as dst:
        delattr(sys, channel)
        single(b"%U", "🐍")
        assert read(dst) == "🐍".encode()


try:
    raise ArithmeticError("handled")
except ArithmeticError as handled:
    with redirect_stdout(File(True)), raw_file(1) as dst:
        assert capture(b"%R", Broken(), saved) is saved
        assert capture(b"%U", "\udfff", saved) is saved
        assert capture(b"%U", "A\0B", saved) is saved
        assert read(dst) == b"A"
        assert sys.exception() is handled
    with redirect_stdout(File()) as ok:
        assert capture(b"%U", "x" * 1300, saved) is saved
    assert ok.received == ["x" * 1300]
    assert sys.exception() is handled
