"""Check the parser's counted and terminated encoding paths."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, size = c.c_void_p, c.c_ssize_t
dest, count = c.POINTER(ptr), c.POINTER(size)
prefix = c.py_object, c.c_char_p, c.c_char_p


def bind(fn, result, *args):
    fn.argtypes, fn.restype = args, result
    return fn


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


plain = bind(lib.client_encode, c.c_int, *prefix, dest)
counted = bind(lib.client_counted_encode, c.c_int, *prefix, dest, count)
pair = bind(lib.client_encode_pair, c.c_int, *prefix, dest, count, c.c_char_p, dest, count)
measure = bind(lib.client_encoded_size, size, *prefix)
free = bind(c.pythonapi.PyMem_Free, None, ptr)


class Binary(bytes):
    def __bytes__(self):
        raise AssertionError("does not consult __bytes__")


class Array(bytearray):
    def __len__(self):
        raise AssertionError("does not consult __len__")


class Text(str):
    def encode(self, *args):
        raise AssertionError("does not consult str.encode")


def check(fmt, x, encoding, data):
    # A plain output ignores its old pointer and always allocates.
    p = ptr(17)
    if b"\0" in data:
        fail(TypeError, plain, (x,), fmt, encoding, p)
        assert p.value == 17
    else:
        assert plain((x,), fmt, encoding, p) == 1
        assert p.value and p.value != 17
        try:
            assert c.string_at(p.value, len(data) + 1) == data + b"\0"
        finally:
            free(p)

    fmt += b"#"
    assert measure((x,), fmt, encoding) == len(data)
    p, n = ptr(), size(-1)
    assert counted((x,), fmt, encoding, p, n) == 1
    try:
        assert n.value == len(data)
        assert c.string_at(p.value, n.value + 1) == data + b"\0"
    finally:
        free(p)

    # The space passed to the parser includes the final NUL. The
    # returned count excludes it. Inspect the untouched suffix too.
    for capacity in {0, len(data), len(data) + 1, len(data) + 4}:
        before = b"@" * (capacity + 5)
        block = c.create_string_buffer(before, len(before))
        p, n = ptr(c.addressof(block)), size(capacity)
        if capacity <= len(data):
            fail(ValueError, counted, (x,), fmt, encoding, p, n)
            assert block.raw == before and n.value == capacity
        else:
            assert counted((x,), fmt, encoding, p, n) == 1
            assert n.value == len(data)
            assert block.raw == data + b"\0" + before[len(data) + 1:]
        assert p.value == c.addressof(block)


for fmt in (b"es", b"et"):
    for name in (None, b"utf-8", b"utf-16le", b"latin-1", b"ascii"):
        for s in ("", "abc", "\0", "a\0\0z", Text("\u00e9"), "\U0001f40d", "\ud800"):
            try:
                data = str.encode(s, name.decode() if name else "utf-8")
            except UnicodeEncodeError:
                p, n = ptr(), size(21)
                fail(UnicodeEncodeError, counted, (s,), fmt + b"#", name, p, n)
                assert p.value is None and n.value == 21
                fail(UnicodeEncodeError, measure, (s,), fmt + b"#", name)
            else:
                check(fmt, s, name, data)
    for bad in (None, object(), 1, memoryview(b"abc")):
        p, n = ptr(), size(7)
        fail(TypeError, counted, (bad,), fmt + b"#", None, p, n)
        assert p.value is None and n.value == 7
    fail(LookupError, measure, ("hello",), fmt + b"#", b"snakeeyes-invalid")
    p, n = ptr(), size(12)
    assert counted((), b"|" + fmt + b"#", None, p, n) == 1
    assert p.value is None and n.value == 12

for ty in (bytes, bytearray, Binary, Array):
    for bs in (b"", b"ok", b"\xe9\x00\xff"):
        fail(TypeError, measure, (ty(bs),), b"es#", None)
        check(b"et", ty(bs), b"snakeeyes-invalid", bs)

# A later failure frees a parser allocation, including clearing its
# pointer. It does not undo a previous count or a caller-owned write.
for fresh in (True, False):
    block = c.create_string_buffer(b"@@@@@")
    p, n = ptr(None if fresh else c.addressof(block)), size(5)
    q, k = ptr(), size(17)
    fail(TypeError, pair, (b"a\0b", 7), b"et#es#", None, p, n, None, q, k)
    assert n.value == 3 and q.value is None and k.value == 17
    if fresh:
        assert p.value is None and block.raw == b"@@@@@\0"
    else:
        assert p.value == c.addressof(block) and block.raw == b"a\0b\0@\0"

# The second input is observed after the first codec ran.
later = bytearray(b"old")
events = []


def encode(s, errors="strict"):
    events.append((s, errors))
    later[:] = b"next\0"
    return b"z", len(s)


def lookup(key):
    if key == "snakeeyes_parser":
        return codecs.CodecInfo(name=key, encode=encode, decode=None)


codecs.register(lookup)
try:
    p, n, q, k = ptr(), size(0), ptr(), size(0)
    assert pair(("A", later), b"es#et#", b"snakeeyes-parser", p, n, None, q, k) == 1
    try:
        assert n.value == 1 and c.string_at(p.value, 2) == b"z\0"
        assert k.value == 5 and c.string_at(q.value, 6) == b"next\0\0"
        assert events == [("A", "strict")]
    finally:
        free(q)
        free(p)
finally:
    codecs.unregister(lookup)

clear = bind(lib.client_clear_encoded, None, dest)
p, n = ptr(), size(0)
assert counted((b"item\0",), b"et#", None, p, n) == 1
clear(p)
assert p.value is None and n.value == 5
