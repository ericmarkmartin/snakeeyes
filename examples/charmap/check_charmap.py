"""Check charmap edges and the deprecated registry conversion APIs."""
import codecs
import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
obj, text, ptr = c.py_object, c.c_char_p, c.c_void_p


def bind(name, *args, result=obj):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls:
        return
    raise AssertionError((fn, args))


build = bind("build", obj)
encode_ptr = bind("encode", obj, ptr)
decode_ptr = bind("decode", text, c.c_ssize_t, ptr, text)
default = bind("default", result=text)
default_decode = bind("default_decode", obj)
from_object = bind("from_object", obj, text, text)
as_encoded_object = bind("as_encoded_object", obj, text, text)
as_decoded_object = bind("as_decoded_object", obj, text, text)
as_encoded_unicode = bind("as_encoded_unicode", obj, text, text)
as_decoded_unicode = bind("as_decoded_unicode", obj, text, text)


def encode(s, mapping):
    return encode_ptr(s, id(mapping))


def decode(data, mapping, errors=None):
    return decode_ptr(data, len(data), id(mapping), errors)


fails(TypeError, build, "")
fails(TypeError, build, b"abc")
compact = build("\0AA\ufffe")
assert not isinstance(compact, dict)
assert encode("\0A", compact) == b"\0\x02"
fails(UnicodeEncodeError, encode, "\ufffe", compact)
assert build("AA\ufffe") == {65: 1, 65534: 2}
assert build("\0\0") == {0: 1}
assert build("\0🐍") == {0: 0, 128013: 1}
assert build("A" * 257 + "Z") == {65: 255}
blocks = "\0" + "".join(chr(128 * i) for i in range(1, 256))
assert isinstance(build(blocks), dict)
assert not isinstance(build(blocks[:-1]), dict)
assert encode("abca", {97: 0, 98: b"\xffAB", 99: b""}) == b"\0\xffAB\0"
fails(TypeError, encode_ptr, "a", None)
fails(TypeError, encode, "a", {97: 256})
fails(TypeError, encode, "a", {97: "wrong type"})
fails(UnicodeEncodeError, encode, "a", {97: None})

assert decode_ptr(b"A\0\xff", 3, None, None) == "A\0ÿ"
assert decode(b"\x01\0", "🐍Z") == "Z🐍"
assert decode(b"ABCD", {65: 0, 66: "xy", 67: "", 68: "\ufffe!"}) == "\0xy\ufffe!"
for mapping in ({65: "\ufffe"}, {65: 65534}, {65: None}, {}, "short"):
    fails(UnicodeDecodeError, decode, b"A", mapping)
    assert decode(b"A", mapping, b"replace") == "\ufffd"
    assert decode(b"A", mapping, b"ignore") == ""
fails(TypeError, decode, b"A", {65: 0x110000})
fails(TypeError, decode, b"A", {65: b"wrong type"})
fails(TypeError, decode, b"A", None)


class Dynamic:
    def __getitem__(self, n):
        if n == 65:
            raise IndexError(n)
        if n == 66:
            return "green"
        raise RuntimeError(n)


assert decode(b"AB", Dynamic(), b"ignore") == "green"
fails(RuntimeError, decode, b"C", Dynamic(), b"ignore")

assert default() == b"utf-8"
raw = "A\0🐍".encode()
for source in (raw, bytearray(raw), memoryview(raw)):
    assert default_decode(source) == "A\0🐍"
    assert from_object(source, None, None) == "A\0🐍"
assert from_object(b"\xff", b"latin1", None) == "ÿ"
assert from_object(b"\xff", None, b"ignore") == ""
fails(TypeError, default_decode, "already decoded")
fails(TypeError, default_decode, object())
fails(TypeError, default_decode, memoryview(b"abcd")[::2])
bad = bytearray(b"\xff")
fails(UnicodeDecodeError, default_decode, bad)
bad.clear()  # failure also releases the export
assert default_decode(bad) == ""
bad.append(65)


class Piece(str):
    pass


events = []
piece = Piece("é")
token = object()


def search(key):
    if key != "snakeeyes_adapter":
        return None

    def convert(s):
        events.append(s)
        return (piece if s == "short" else token, 0)

    return codecs.CodecInfo(name=key, encode=convert, decode=convert)


key = b"snakeeyes-adapter"
codecs.register(search)
with warnings.catch_warnings():
    warnings.simplefilter("error", DeprecationWarning)
    for fn in (as_encoded_object, as_decoded_object, as_encoded_unicode, as_decoded_unicode):
        fails(DeprecationWarning, fn, "short", key, None)
        fails(TypeError, fn, 1, key, None)
    assert not events
    warnings.simplefilter("ignore", DeprecationWarning)
    assert as_encoded_object("x", key, None) is token
    assert as_decoded_object("x", key, None) is token
    fails(TypeError, as_encoded_unicode, "x", key, None)
    fails(TypeError, as_decoded_unicode, "x", key, None)
    assert as_encoded_unicode("short", key, None) is piece
    canonical = as_decoded_unicode("short", key, None)
    assert canonical == piece and type(canonical) is str
    assert events == ["x"] * 4 + ["short"] * 2
    assert as_encoded_object("é", None, None) == b"\xc3\xa9"
codecs.unregister(search)
