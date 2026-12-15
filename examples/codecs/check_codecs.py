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
assert bind("bytes", ptr)(raw) == b"A"
result = sized_array(raw, len(raw))
assert type(result) is bytearray and result == raw
assert sized_unicode(raw, len(raw)) == sample
fails(UnicodeDecodeError, sized_unicode, b"\xff", 1)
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
