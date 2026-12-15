"""Exercise special method dispatch, exact-type fast paths and escaping."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("repr", "str", "ascii", "bytes", "bytes_from", "bytearray_from", "format", "bytes_repr"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object]
    fn.restype = c.py_object
lib.client_repr_twice.argtypes = [c.py_object]
lib.client_repr_twice.restype = c.py_object
lib.client_format.argtypes = [c.py_object, c.py_object]
lib.client_bytes_repr.argtypes = [c.py_object, c.c_int]
null = c.py_object()


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls as error:
        return error
    raise AssertionError(f"expected {cls.__name__}")


assert lib.client_str(null) == lib.client_repr(null) == lib.client_ascii(null) == "<NULL>"
assert lib.client_bytes(null) == b"<NULL>"
text = "exact string 🐍"
assert lib.client_str(text) is text
assert lib.client_format(text, null) is text
assert lib.client_format(text, "") is text
assert lib.client_format(123, null) == "123"
assert lib.client_format(123, "04x") == "007b"
fails(SystemError, lib.client_format, 123, None)
raw = b"exact bytes"
assert lib.client_bytes(raw) is raw and lib.client_bytes_from(raw) is raw
fails(TypeError, lib.client_bytes, 3)
fails(TypeError, lib.client_bytes_from, 3)
assert lib.client_bytearray_from(3) == bytearray(3)

events = []


class Special:
    def __repr__(self):
        events.append("repr")
        return "a\0\n\x7f\x80\xff\u0100\ud800\uffff\U00010000🐍"

    def __str__(self):
        events.append("str")
        return "special"

    def __format__(self, spec):
        events.append(("format", spec))
        return "format:" + spec

    def __bytes__(self):
        events.append("bytes")
        return b"custom"

    def __iter__(self):
        events.append("iter")
        return iter((0, 255))


obj = Special()
assert lib.client_ascii(obj) == "a\0\n\x7f" + r"\x80\xff\u0100\ud800\uffff\U00010000\U0001f40d"
assert lib.client_str(obj) == "special"
assert lib.client_format(obj, null) == "format:"
assert lib.client_format(obj, "x") == "format:x"
assert lib.client_bytes(obj) == b"custom"
assert lib.client_bytes_from(obj) == b"\0\xff"
assert lib.client_bytearray_from(obj) == bytearray([0, 255])
assert events == ["repr", "str", ("format", ""), ("format", "x"), "bytes", "iter", "iter"]


class Invalid:
    def __repr__(self, *args):
        return 42

    __str__ = __format__ = __bytes__ = __repr__


failure = RuntimeError("callback failed")


class Broken:
    def __repr__(self, *args):
        raise failure

    __str__ = __format__ = __bytes__ = __repr__


for fn in (lib.client_repr, lib.client_ascii, lib.client_str, lib.client_format, lib.client_bytes):
    extra = ("",) if fn is lib.client_format else ()
    fails(TypeError, fn, Invalid(), *extra)
    assert fails(RuntimeError, fn, Broken(), *extra) is failure

for data in (b"", b"'", b"\"'", b"\0\t\n\r\\", bytes(range(256))):
    assert lib.client_bytes_repr(data, 1) == repr(data)
    assert lib.client_bytes_repr(data, -1) == repr(data)
assert lib.client_bytes_repr(b"'", 0) == r"b'\''"


lib.client_ascii_bytes.argtypes = [c.py_object]
lib.client_ascii_bytes.restype = c.py_object
assert lib.client_ascii_bytes(null) == b"<NULL>"
assert fails(RuntimeError, lib.client_ascii_bytes, Broken()) is failure
fails(TypeError, lib.client_ascii_bytes, Invalid())


class ReprText(str):
    def __del__(self):
        events.append("released")


class Temporary:
    def __repr__(self):
        events.append("temporary")
        return ReprText("a\0b")


events.clear()
assert lib.client_ascii_bytes(Temporary()) == b"a\x00b"
assert events == ["temporary", "released"]

# CPython's ASCII encoder handles this error mode internally.
saved = codecs.lookup_error("backslashreplace")


def unexpected_handler(exc):
    raise AssertionError("used a replacement from the registry")


try:
    codecs.register_error("backslashreplace", unexpected_handler)
    assert lib.client_ascii_bytes(obj) == (
        b"a\0\n\x7f" + rb"\x80\xff\u0100\ud800\uffff\U00010000\U0001f40d"
    )
finally:
    codecs.register_error("backslashreplace", saved)


class Unavailable:
    def __get__(self, target, owner):
        events.append("getter")
        raise failure


class LookupFailure:
    __repr__ = __str__ = __bytes__ = __format__ = Unavailable()


# The generic repr slot clears lookup errors before using its default
# name/address string. A failing method body still propagates above.
obj = LookupFailure()
events.clear()
fallback = lib.client_repr(obj)
assert fallback.endswith(f" object at {id(obj):#x}>"), fallback
assert lib.client_ascii(obj) == fallback
for fn in (lib.client_str, lib.client_format, lib.client_bytes):
    extra = ("",) if fn is lib.client_format else ()
    assert fails(RuntimeError, fn, obj, *extra) is failure
assert events == ["getter"] * 5, events
failure.__traceback__ = None


class Replacing:
    def __get__(self, target, owner):
        events.append("replace")
        owner.__repr__ = lambda self: "updated"
        raise LookupError("switch repr")


class ReplaceOnRead:
    __repr__ = Replacing()


obj = ReplaceOnRead()
events.clear()
assert lib.client_repr(obj).endswith(f" object at {id(obj):#x}>")
assert lib.client_repr(obj) == "updated"
assert events == ["replace"], events


class WrongAnswer:
    def __del__(self):
        events.append("release invalid")


class Bound:
    def __call__(self, *args):
        events.append(("invoke", args))
        return WrongAnswer()

    def __del__(self):
        events.append("release method")


class BoundDescriptor:
    def __get__(self, target, owner):
        events.append("bind")
        return Bound()


class BadAnswer:
    __repr__ = __str__ = __bytes__ = __format__ = BoundDescriptor()


obj = BadAnswer()
for fn in (lib.client_repr, lib.client_str, lib.client_bytes, lib.client_format):
    args = ("x",) if fn is lib.client_format else ()
    events.clear()
    fails(TypeError, fn, obj, *args)
    assert events == ["bind", ("invoke", args), "release method", "release invalid"], events


class NonAscii:
    def __repr__(self):
        events.append("render")
        return ReprText("\U0001f40d")


events.clear()
assert lib.client_ascii(NonAscii()) == r"\U0001f40d"
assert events == ["render", "released"], events


# A failed getter installs the method for the second call in the same
# C client. A raised body exception or invalid answer is observable.
def run_replacement(mode):
    class Installing:
        def __get__(self, target, owner):
            events.append("replace")
            owner.__repr__ = installed
            raise LookupError("new method installed")

    def installed(target):
        events.append("installed")
        if mode == "throw":
            raise failure
        if mode == "invalid":
            return WrongAnswer()
        return "updated"

    class Device:
        __repr__ = Installing()

    obj = Device()
    obj.__repr__ = lambda: "instance decoy"
    events.clear()
    if mode == "throw":
        assert fails(RuntimeError, lib.client_repr_twice, obj) is failure
        failure.__traceback__ = None
    elif mode == "invalid":
        fails(TypeError, lib.client_repr_twice, obj)
    else:
        assert lib.client_repr_twice(obj) == "updated"
    assert events == ["replace", "installed"] + (["release invalid"] if mode == "invalid" else [])


for mode in ("return", "throw", "invalid"):
    run_replacement(mode)


class RenderTwice:
    def __repr__(self):
        if not events:
            events.append("first")
            return ReprText("held")
        events.append("second")
        raise failure


events.clear()
assert fails(RuntimeError, lib.client_repr_twice, RenderTwice()) is failure
assert events == ["first", "second", "released"], events
failure.__traceback__ = None


class RenderOnce:
    def __repr__(self):
        events.append("only")
        raise failure


events.clear()
assert fails(RuntimeError, lib.client_repr_twice, RenderOnce()) is failure
assert events == ["only"], events
failure.__traceback__ = None
