"""Check CPython 3.13 exception member access, position clipping and ownership."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj = c.py_object
index = c.c_ssize_t
ptr = c.POINTER(index)
chars = c.c_char_p
decref = c.pythonapi.Py_DecRef
decref.argtypes = [c.c_void_p]
decref.restype = None
low, high = -sys.maxsize - 1, sys.maxsize


def bind(name, args, result=c.c_int):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError(f"expected {error.__name__}")


lib.inspect_bad_input.argtypes = [obj, c.c_int]
lib.inspect_bad_input.restype = c.c_int
create = bind("create", [chars, chars, index, index, index, chars], obj)
encoded = "some🐍".encode()
reason = "café".encode()
raw = b"x\0\xffignored"
made = create(encoded, raw, 3, low, high, reason)
assert type(made) is UnicodeDecodeError
assert made.args == ("some🐍", raw[:3], low, high, "café")
assert made.encoding == "some🐍" and made.object == raw[:3] and made.reason == "café"
assert made.start == low and made.end == high
fails(UnicodeDecodeError, create, b"\xff", raw, 3, 0, 1, reason)
fails(UnicodeDecodeError, create, encoded, raw, 3, 0, 1, b"\xff")

for kind, make in (
    ("decode", lambda data: UnicodeDecodeError("enc", data, 0, 1, "bad")),
    ("encode", lambda data: UnicodeEncodeError("enc", data, 0, 1, "bad")),
    ("translate", lambda data: UnicodeTranslateError(data, 0, 1, "bad")),
):
    get = {side: bind(f"{kind}_{side}", [obj, ptr]) for side in ("start", "end")}
    set_pos = {side: bind(f"{kind}_set_{side}", [obj, index]) for side in ("start", "end")}
    set_reason = bind(f"{kind}_set_reason", [obj, chars])
    data = b"a\0\xff" if kind == "decode" else "a\0🐍"
    exc = make(data)
    unfixed = type(exc).__new__(type(exc))
    original_args = exc.args
    for field in ("object", "reason", "encoding"):
        if field == "encoding" and kind == "translate":
            continue
        read = bind(f"{kind}_{field}", [obj], c.c_void_p)
        # Dynamic objects make reference transfers observable on CPython.
        value = bytes(bytearray(data)) if kind == "decode" and field == "object" else "".join([field, "!"])
        setattr(exc, field, value)
        before = sys.getrefcount(value)
        address = read(exc)
        assert address == id(value) and sys.getrefcount(value) == before + 1
        decref(address)
        assert sys.getrefcount(value) == before
        setattr(exc, field, 42)
        fails(TypeError, read, exc)
        delattr(exc, field)
        fails(TypeError, read, exc)
        fails(TypeError, read, unfixed)

    assert set_reason(exc, reason) == 0 and exc.reason == "café"
    fails(UnicodeDecodeError, set_reason, exc, b"\xff")
    assert exc.reason == "café"
    events = []

    class Old:
        def __del__(self):
            events.append(exc.reason)
            exc.reason = "modified"

    exc.reason = Old()
    assert set_reason(exc, b"installed") == 0
    assert events == ["installed"] and exc.reason == "modified"
    assert exc.args is original_args

    # Neither missing nor ill-typed input should allow a partial output write.
    for bad in (unfixed, exc):
        for side in ("start", "end"):
            slot = index(777)
            assert set_pos[side](bad, -73) == 0
            fails(TypeError, get[side], bad, slot)
            assert slot.value == 777
            bad.object = "wrong" if kind == "decode" else b"wrong"
            fails(TypeError, get[side], bad, slot)
            assert slot.value == 777

        if kind != "translate":
            assert lib.inspect_bad_input(bad, kind == "decode") == 1
            assert getattr(bad, "start" if kind == "decode" else "end") == -42

    for content in (data, data[:0], data[:1]):
        exc.object = content
        size = len(content)
        for pos in (low, -1, 0, 1, size - 1, size, size + 1, high):
            for side, expected in (
                ("start", min(max(0, pos), size - 1)),
                ("end", min(max(1, pos), size)),
            ):
                slot = index(777)
                assert set_pos[side](exc, pos) == 0
                assert get[side](exc, slot) == 0 and slot.value == expected
                assert getattr(exc, side) == pos
                if (kind, side) in (("decode", "start"), ("encode", "end")):
                    fn = bind(f"{kind}_roundtrip", [obj, index, ptr])
                    slot.value = 777
                    assert fn(exc, pos, slot) == 0 and slot.value == expected
                    assert getattr(exc, side) == pos
    assert exc.args is original_args


# The encoding is converted first and can replace the handler used for
# the later reason. A reason assignment uses the same default decoding.
saved = codecs.lookup_error("strict")


def reason_handler(error):
    return "recovered", error.end


def encoding_handler(error):
    codecs.register_error("strict", reason_handler)
    return "custom", error.end


try:
    codecs.register_error("strict", encoding_handler)
    made = create(b"\xff", raw, 3, 0, 1, b"\xff")
    assert made.args == ("custom", raw[:3], 0, 1, "recovered")
    assert bind("decode_set_reason", [obj, chars])(made, b"new \xff") == 0
    assert made.reason == "new recovered" and made.args[-1] == "recovered"
finally:
    codecs.register_error("strict", saved)
