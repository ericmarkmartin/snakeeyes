"""Exercise bytes, Unicode encoders and decoders through the Limited API."""
import codecs
import ctypes as c
import os
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, size = c.py_object, c.c_char_p, c.c_ssize_t


def bind(name, *args):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = obj
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls:
        return
    raise AssertionError(fn)


sample = "A\x00é🐍"
raw = sample.encode()
for name, codec, s in [
    ("ascii", "ascii", "a\x00b"), ("latin", "latin1", "é"),
    ("utf8", "utf-8", sample), ("utf16", "utf-16", sample), ("utf32", "utf-32", sample),
    ("utf7", "utf-7", sample), ("escape", "unicode_escape", sample),
    ("raw", "raw_unicode_escape", sample),
]:
    encoded = s.encode(codec)
    if name != "utf7":
        encode = bind("encode_" + name, obj)
        assert encode(s) == encoded
        if name in {"ascii", "latin"}:
            fails(UnicodeEncodeError, encode, sample)
        if name in {"utf8", "utf16", "utf32"}:
            fails(UnicodeEncodeError, encode, "\ud800")
    if name not in {"utf16", "utf32"}:
        decode = bind("decode_" + name, ptr, size, ptr)
        assert decode(encoded, len(encoded), None) == s

sized_bytes = bind("sized_bytes", ptr, size)
sized_array = bind("sized_array", ptr, size)
sized_unicode = bind("sized_unicode", ptr, size)
assert sized_bytes(raw, len(raw)) == raw
empty_bytes = b""
assert sized_bytes(None, 0) is empty_bytes
assert sized_bytes(raw, 0) is empty_bytes
for octet in range(256):
    source = bytes((octet, 0, 255))
    one = sized_bytes(source, 1)
    assert one == source[:1] and one is sized_bytes(source, 1)
for length in [*range(2, 9), 511, 512, 513, 1024]:
    source = bytes(i & 255 for i in range(length))
    copy = sized_bytes(source, length)
    assert copy == source and copy is not source
fails(SystemError, sized_bytes, None, -1)
fails(OverflowError, sized_bytes, None, sys.maxsize)
string_bytes = bind("bytes", ptr)
assert string_bytes(raw) == b"A"
assert string_bytes(b"\0hidden") is empty_bytes
for octet in range(1, 256):
    source = bytes((octet, 0, 255))
    assert string_bytes(source) is sized_bytes(source, 1)
for length in [*range(2, 9), 511, 512, 513, 1024]:
    prefix = bytes(1 + i % 255 for i in range(length))
    source = c.create_string_buffer(prefix + b"\0suffix")
    value = string_bytes(source)
    assert value == prefix and value is not string_bytes(source)
    source[0] = b"\0"
    assert value == prefix  # copied before the source changed
result = sized_array(raw, len(raw))
assert type(result) is bytearray and result == raw
assert sized_array(None, 0) == bytearray()
fails(SystemError, sized_array, None, -1)
fails(SystemError, sized_array, None, -sys.maxsize - 1)
fails(MemoryError, sized_array, None, sys.maxsize)
for length in [0, 1, 2, 3, 7, 8, 9, 255, 256, 257, 511, 512, 513]:
    source = bytes(i & 255 for i in range(length))
    first = sized_array(source, length)
    second = sized_array(source, length)
    assert first is not second and first == second == source
    first.append(1)
    assert first == source + b"\1" and second == source
    # A NULL input leaves the payload uninitialized. Fill every byte
    # through a writable view before inspecting the contents.
    destination = sized_array(None, length)
    with memoryview(destination) as writable:
        assert writable.nbytes == length and not writable.readonly
        writable[:] = source
    assert destination == source
assert sized_unicode(raw, len(raw)) == sample
fails(UnicodeDecodeError, sized_unicode, b"\xff", 1)
empty = ""
assert sized_unicode(None, 0) is empty
assert sized_unicode(b"", 0) is empty
for source, n, reason in [
    (None, -1, "Negative size passed to PyUnicode_FromStringAndSize"),
    (b"data", -1, "Negative size passed to PyUnicode_FromStringAndSize"),
    (None, 1, "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize"),
]:
    try:
        sized_unicode(source, n)
    except SystemError as error:
        assert str(error) == reason
    else:
        raise AssertionError("invalid Unicode source accepted")

# Shortest encodings at each width and both sides of the surrogate gap.
edges = "\x7f\x80\u07ff\u0800\ud7ff\ue000\uffff\U00010000\U0010ffff"
encoded_edges = edges.encode()
assert sized_unicode(encoded_edges, len(encoded_edges)) == edges
for malformed in (b"\xc0\x80", b"\xe0\x9f\xbf", b"\xed\xa0\x80",
                  b"\xf0\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"A\xf0\x9f"):
    fails(UnicodeDecodeError, sized_unicode, malformed, len(malformed))

assert bind("encode_fs", obj)(sample) == os.fsencode(sample)
assert bind("fs", ptr)(raw) == "A"
assert bind("sized_fs", ptr, size)(raw, len(raw)) == os.fsdecode(raw)
assert bind("encode_locale", obj, ptr)("abc", None) == b"abc"
assert bind("decode_locale", ptr, ptr)(b"abc", None) == "abc"
assert bind("decode_locale_size", ptr, size, ptr)(b"abc", 3, None) == "abc"

encode = bind("encode", obj, ptr, ptr)
decode = bind("decode", ptr, size, ptr, ptr)
assert encode(sample, None, None) == raw
assert decode(raw, len(raw), None, None) == sample
assert encode(sample, b"ascii", b"ignore") == b"A\x00"
assert decode(b"\xff", 1, b"utf8", b"replace") == "\ufffd"
fails(LookupError, decode, b"abc", 3, b"missing-encoding", None)
events = []


def recover(error):
    events.append(error.start)
    return "?", error.end


codecs.register_error("snakeeyes", recover)
assert lib.client_decode_utf8(b"x\xffy", 3, b"snakeeyes") == "x?y"
assert events == [1]


# In CPython 3.13, errors=NULL can reach the handler currently registered
# under "strict". Successful conversions on valid data need no handler.
saved = codecs.lookup_error("strict")
events.clear()
try:
    codecs.register_error("strict", recover)
    assert bind("encode_utf8", obj)(sample) == raw
    assert sized_unicode(raw, len(raw)) == sample
    assert events == []
    for name, expected in [("utf8", b"?"), ("utf16", b"\xff\xfe?\0"),
                           ("utf32", b"\xff\xfe\0\0?\0\0\0")]:
        assert bind("encode_" + name, obj)(chr(0xd801)) == expected
    # The default ASCII and Latin-1 encoder paths raise directly.
    for name in ("ascii", "latin"):
        fails(UnicodeEncodeError, bind("encode_" + name, obj), chr(0xd801))
    assert bind("decode_ascii", ptr, size, ptr)(b"\xff", 1, None) == "?"
    assert bind("decode_utf8", ptr, size, ptr)(b"\xff", 1, None) == "?"
    assert sized_unicode(b"\xff", 1) == "?"
    assert events == [0] * 6
finally:
    codecs.register_error("strict", saved)
fails(UnicodeDecodeError, sized_unicode, b"\xff", 1)
