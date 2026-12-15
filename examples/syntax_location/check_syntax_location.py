"""Check source-line selection and pending exception identity on CPython."""

import ctypes as c
import os
import sys
import tempfile
from pathlib import Path


lib = c.PyDLL(sys.argv[1])


def bind(name, *args):
    f = getattr(lib, "inspect_" + name)
    f.argtypes = args
    f.restype = c.py_object
    return f


observe = bind("text", c.c_char_p, c.c_int)
location = bind("location", c.py_object, c.c_char_p, c.c_int)
column = bind("column", c.py_object, c.c_char_p, c.c_int, c.c_int)
capture = bind("capture", c.py_object, c.c_char_p)


def text(path, n):
    value, error = observe(path, n)
    assert error is None, (path, n, error)
    return value


def check_source(data, expected):
    source.write_bytes(data)
    assert text(path, -1) is text(path, 0) is None
    for n, line in enumerate(expected, 1):
        assert text(path, n) == line, (n, line, text(path, n))
    assert text(path, len(expected) + 1) is None


with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "input.py"
    path = os.fsencode(source)
    assert text(None, 1) is None
    assert text(path, 1) is None
    check_source(b"", [])
    check_source(b"\xef\xbb\xbfabc\r\ndef\rghi\n", ["abc\n", "def\n", "ghi\n"])
    check_source(b"# coding: latin-1\n\xe9\nlast", ["# coding: latin-1\n", "é\n", "last"])
    check_source(b"# header\nb\x00c\n\xff\n", ["# header\n", "b\0c\n", "\ufffd\n"])
    check_source(b"a" * 2000 + b"\r\nend", ["a" * 999, "end"])
    check_source(b"\xef\xbb\xbf" + b"a" * 998 + b"\nnext", ["a" * 996, "next"])
    # On the pinned CPython a tokenizer error may accompany either return.
    source.write_bytes(b"\xef\xbb\xbf]\n")
    value, error = observe(path, 1)
    assert value == "]\n" and type(error) is SyntaxError
    value, error = observe(path, 2)
    assert value is None and type(error) is SyntaxError
    exc = SyntaxError("original")
    assert capture(exc, path) is exc and exc.text == "]\n"
    assert location(exc, path, 2) is exc
    source.write_bytes(b"# coding: latin-1\n]\n")
    value, error = observe(path, 2)
    assert value == "]\n" and type(error) is SyntaxError
    # Without an encoding result, CPython clears the tokenizer error.
    check_source(b"]\n", ["]\n"])
    check_source(b"one\ntwo\n", ["one\n", "two\n"])

    exc = SyntaxError("bad token")
    assert column(exc, path, 2, 5) is exc
    assert (exc.lineno, exc.offset, exc.end_lineno, exc.end_offset) == (2, 5, 2, None)
    assert exc.filename == str(source) and exc.text == "two\n"
    assert location(exc, None, -3) is exc
    assert (exc.lineno, exc.offset, exc.end_lineno, exc.end_offset) == (-3, None, None, None)
    assert exc.filename == str(source) and exc.text == "two\n"

    exc = ValueError("parse failed")
    assert capture(exc, path) is exc
    assert exc.lineno == 1 and exc.offset is None and exc.text == "one\n"
    assert exc.msg == "parse failed" and exc.print_file_and_line is None
    assert column(exc, None, 1, 0) is exc and exc.offset == 0

    assignments = []

    class Reject(Exception):
        def __setattr__(self, key, value):
            assignments.append((key, value))
            raise RuntimeError("rejected")

    exc = Reject("keep this one")
    assert capture(exc, path) is exc
    assert assignments == [
        ("lineno", 1), ("offset", None), ("end_lineno", 1), ("end_offset", None),
        ("filename", str(source)), ("text", "one\n"),
        ("msg", "keep this one"), ("print_file_and_line", None),
    ]

    class NoMessage(Exception):
        def __str__(self):
            raise LookupError("cannot stringify")

    exc = NoMessage()
    assert capture(exc, None) is exc
    assert not hasattr(exc, "msg") and exc.print_file_and_line is None
