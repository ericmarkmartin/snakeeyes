"""UTF-8 composition, including replacement and second-call failure."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
decode, roundtrip = lib.client_from_utf8, lib.client_roundtrip
for fn in (decode, roundtrip):
    fn.argtypes = [c.py_object]
    fn.restype = c.py_object


class Text(str):
    def __str__(self):
        raise AssertionError("UTF-8 uses the string payload")


boundaries = [0, 127, 128, 2047, 2048, 0xd7ff, 0xe000, 65535, 65536, 0x10ffff]
for value in ["", "a", "x\0y", "é☃🐍", Text("z\0🐍"), "".join(map(chr, boundaries))]:
    result = roundtrip(value)
    assert type(result) is str and result == value
    assert decode(value.encode()) == value

for ch in (0xd800, 0xdfff):
    try:
        roundtrip(chr(ch))
    except UnicodeEncodeError as exc:
        assert exc.start == 0 and exc.end == 1
    else:
        raise AssertionError("unencodable surrogate")

# Force failure in the second API. The replacement bytes reach the decoder,
# and Py_DecRef must preserve the new pending exception.
events = []
failure = RuntimeError("during UTF-8 decoding")


def recover(exc):
    events.append(type(exc))
    if isinstance(exc, UnicodeEncodeError):
        return b"\xff", exc.end
    assert isinstance(exc, UnicodeDecodeError) and exc.object == b"x\xffy"
    raise failure


saved = codecs.lookup_error("strict")
try:
    codecs.register_error("strict", recover)
    assert roundtrip("x🐍y") == "x🐍y" and not events
    try:
        roundtrip("x" + chr(0xd820) + "y")
    except RuntimeError as exc:
        assert exc is failure
    else:
        raise AssertionError("the decoder exception was lost")
    assert events == [UnicodeEncodeError, UnicodeDecodeError]
    codecs.register_error("strict", lambda exc: ("?", exc.end))
    assert roundtrip(chr(0xd830)) == "?"
finally:
    codecs.register_error("strict", saved)
