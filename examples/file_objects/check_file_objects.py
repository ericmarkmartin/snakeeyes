"""Exercise file callbacks, descriptor conversion and reference release."""
import _io
import ctypes as c
import io
import os
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
obj, ptr, string, integer = c.py_object, c.c_void_p, c.c_char_p, c.c_int


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = args
    return fn


def fails(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


open_fd = bind("client_open", obj, integer, string, string, integer, string, string, string, integer)
descriptor = bind("client_descriptor", integer, obj)
get_line = bind("client_line", obj, ptr, integer)
write = bind("client_object", integer, ptr, ptr, integer)
text = bind("client_text", integer, string, ptr)
echo = bind("client_echo", integer, obj)
pending = bind("test_pending", integer, ptr)


def line(file, size):
    return get_line(id(file), size)


assert descriptor(0) == 0
assert descriptor(2**31 - 1) == 2**31 - 1
fails(OverflowError, descriptor, 2**31)
fails(OverflowError, descriptor, -2**31 - 1)
fails(ValueError, descriptor, -1)
fails(TypeError, descriptor, None)


class Descriptor:
    def __init__(self, value):
        self.value = value

    def fileno(self):
        return self.value


class OnlyIndex:
    def __index__(self):
        raise AssertionError("unexpected integer coercion")


assert descriptor(Descriptor(12)) == 12
fails(TypeError, descriptor, Descriptor(OnlyIndex()))
fails(TypeError, descriptor, OnlyIndex())
fails(ValueError, descriptor, Descriptor(-1))
fails(OverflowError, descriptor, Descriptor(2**50))
with warnings.catch_warnings():
    warnings.simplefilter("error")
    fails(RuntimeWarning, descriptor, True)
    assert descriptor(Descriptor(True)) == 1

source = io.StringIO("🐍abc\nnext\r\n")
assert line(source, 2) == "🐍a"
assert line(source, 0) == "bc\n"
assert line(source, -7) == "next\r"
assert line(source, 0) == ""
fails(EOFError, line, source, -1)
raw = io.BytesIO(b"ab\0c\n\n")
assert line(raw, -1) == b"ab\0c"
assert line(raw, -1) == b""
fails(EOFError, line, raw, -1)
fails(SystemError, get_line, None, 0)

events = []


class Duplex:
    def __init__(self, payload):
        self.payload = payload

    def readline(self, *args):
        events.append(("read", args))
        return self.payload

    @property
    def write(self):
        events.append("lookup")
        return self.record

    def record(self, value):
        events.append(("write", value))
        return object()


stream = Duplex("abcdef\n")
assert line(stream, 1) is stream.payload
assert line(stream, -1) == "abcdef"
assert events == [("read", (1,)), ("read", ())]
events.clear()
fails(TypeError, echo, Duplex(33))
assert events == [("read", ())]
events.clear()
before = sys.getrefcount(stream.payload)
assert echo(stream) == 0
assert events == [("read", ()), "lookup", ("write", stream.payload)]
events.clear()
assert sys.getrefcount(stream.payload) == before


class Broken(Duplex):
    def record(self, value):
        raise LookupError("write failed")


bad = Broken("line\n")
before = sys.getrefcount(bad.payload)
fails(LookupError, echo, bad)
assert sys.getrefcount(bad.payload) == before


class Item:
    def __str__(self):
        events.append("str")
        return "plain"

    def __repr__(self):
        events.append("repr")
        return "quoted"


item = Item()
events.clear()
assert write(id(item), id(stream), 0) == 0
assert write(id(item), id(stream), 1) == 0
assert events == ["lookup", "repr", ("write", "quoted"), "lookup", "str", ("write", "plain")]
events.clear()
assert write(None, id(stream), 1) == 0
assert events == ["lookup", ("write", "<NULL>")]
fails(TypeError, write, id(item), None, 1)
fails(SystemError, text, b"x", None)
events.clear()
assert pending(id(stream)) == pending(None) == -1
fails(UnicodeDecodeError, text, b"\xff", id(stream))
assert not events
assert text("🐍\0ignored".encode(), id(stream)) == 0
assert events == ["lookup", ("write", "🐍")]

# _io.open lookup can lead to arbitrary code. The legacy name is ignored.
original = _io.open
try:
    _io.open = lambda *args: args
    assert open_fd(42, b"\xff", b"r", -1, b"ascii", None, b"\n", -1) == (
        42, "r", -1, "ascii", None, "\n", True
    )
finally:
    _io.open = original

read_end, write_end = os.pipe()
try:
    with open_fd(read_end, None, b"rb", 0, None, None, None, 0) as reader:
        with open_fd(write_end, None, b"wb", 0, None, None, None, 1) as writer:
            assert descriptor(reader) == read_end
            assert writer.write(b"line\n") == 5
        fails(OSError, os.fstat, write_end)
        write_end = None
        assert line(reader, -1) == b"line"
    os.fstat(read_end)
finally:
    os.close(read_end)
    if write_end is not None:
        os.close(write_end)
