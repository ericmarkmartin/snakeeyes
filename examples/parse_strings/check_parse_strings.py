"""Check address identity, partial writes, UTF-8 lengths and nullable inputs."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
size = c.c_ssize_t
dest = c.POINTER(ptr)
count = c.POINTER(size)


def bind(fn, result, *types):
    fn.argtypes = types
    fn.restype = result
    return fn


text = bind(lib.client_text, c.c_int, c.py_object, c.c_char_p, dest)
counted = bind(lib.client_counted_text, c.c_int, c.py_object, c.c_char_p, dest, count)
pair = bind(lib.client_text_pair, c.c_int, c.py_object, c.c_char_p, dest, count, dest)
length = bind(lib.client_text_size, size, c.py_object, c.c_char_p, dest)
utf8 = bind(c.pythonapi.PyUnicode_AsUTF8AndSize, ptr, c.py_object, count)
as_bytes = bind(c.pythonapi.PyBytes_AsString, ptr, c.py_object)


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


class Text(str):
    def __str__(self):
        raise AssertionError("called __str__")

    def encode(self, *args):
        raise AssertionError("called encode")


class Bytes(bytes):
    def __len__(self):
        raise AssertionError("called __len__")


class Pretend:
    def __str__(self):
        raise AssertionError("called __str__")


strings = ["", "ok", "é", "\U0001f40d", Text("a\x00b"), "\x00", "xy\x00\x00z"]
for fmt in (b"s", b"z"):
    for s in strings:
        data = str.encode(s)
        p, n = ptr(17), size(17)
        if b"\x00" in data:
            fail(ValueError, text, (s,), fmt, p)
            assert p.value == 17
        else:
            assert text((s,), fmt, p) == 1
            assert c.string_at(p.value) == data
        assert counted((s,), fmt + b"#:probe", p, n) == 1
        assert n.value == len(data)
        assert c.string_at(p.value, n.value + 1) == data + b"\x00"
        assert p.value == utf8(s, None)
        p.value = 17
        assert length((s,), fmt + b"#", p) == len(data) and p.value == utf8(s, None)
    for data in (b"", b"x", b"x\x00y", Bytes(b"xx\x00\x00")):
        p, n = ptr(17), size(17)
        fail(TypeError, text, (data,), fmt, p)
        assert p.value == 17
        assert counted((data,), fmt + b"#", p, n) == 1
        assert n.value == bytes.__len__(data) and p.value == as_bytes(data)
    for bad in (bytearray(b"x"), memoryview(b"x"), Pretend(), 42):
        p, n = ptr(17), size(17)
        fail(TypeError, text, (bad,), fmt, p)
        assert p.value == 17
        fail(TypeError, counted, (bad,), fmt + b"#", p, n)
        # convertbuffer clears the pointer before rejecting the exporter.
        assert p.value is None and n.value == 17
        p.value = 17
        fail(TypeError, length, (bad,), fmt + b"#", p)
        assert p.value is None
    p, n = ptr(17), size(17)
    fail(UnicodeEncodeError, counted, ("\udc01",), fmt + b"#", p, n)
    assert p.value == n.value == 17
    fail(UnicodeEncodeError, length, ("\udc01",), fmt + b"#", p)
    assert p.value == 17
    assert counted((), b"|" + fmt + b"#", p, n) == 1
    assert p.value == n.value == 17
    fail(TypeError, counted, (), fmt + b"#", p, n)
    assert p.value == n.value == 17

p, n = ptr(17), size(17)
assert text((None,), b"z", p) == 1 and p.value is None
p.value = 17
assert counted((None,), b"z#", p, n) == 1 and p.value is None and n.value == 0
assert length((None,), b"z#", p) == 0 and p.value is None
p.value = 17
fail(TypeError, text, (None,), b"s", p)
assert p.value == 17

first = Text("\u00e9\x00")
p, n, q = ptr(17), size(17), ptr(29)
fail(ValueError, pair, (first, first), b"s#s", p, n, q)
assert p.value == utf8(first, None) and n.value == 3 and q.value == 29
p, n, q = ptr(17), size(17), ptr(29)
fail(ValueError, pair, (first, "a\x00"), b"s#s", p, n, q)
assert p.value == utf8(first, None) and n.value == 3 and q.value == 29
assert pair((first, None), b"s#z", p, n, q) == 1
assert p.value == utf8(first, None) and n.value == 3 and q.value is None
