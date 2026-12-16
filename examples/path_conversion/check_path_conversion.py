"""Exercise __fspath__, filesystem codecs and converter cleanup."""
import ctypes as c
import os
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr = c.py_object, c.c_void_p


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
    raise AssertionError((cls, fn, args))


path = bind("path", obj)
converter = bind("converter", ptr, c.POINTER(ptr), result=c.c_int)
decoder = bind("decoder", ptr, c.POINTER(ptr), result=c.c_int)
check = bind("check_path", obj, result=c.c_int)
decode = bind("decode_path", obj)


def converted(fn, value):
    out = ptr()
    assert fn(id(value), out) == 0x20000
    assert out.value
    result = c.cast(out, obj).value
    assert fn(None, out) == 1 and out.value is None
    return result


def rejected(fn, value, cls):
    out = ptr(1)
    fails(cls, fn, id(value), out)
    assert out.value == 1


class Text(str):
    def __fspath__(self):
        raise AssertionError("known strings bypass the method")


class Bytes(bytes):
    def __fspath__(self):
        raise AssertionError("known bytes bypass the method")


class Path:
    def __init__(self, value):
        self.value = value
        self.calls = 0

    def __fspath__(self):
        self.calls += 1
        return self.value


for value in ("", b"", "a🐍", b"raw\xff", Text("abc"), Bytes(b"abc")):
    assert path(value) is value
    assert decode(value) == os.fsdecode(value)
    assert check(value) == 1
    assert converted(converter, value) == os.fsencode(value)
    assert converted(decoder, value) == os.fsdecode(value)
    if isinstance(value, bytes):
        assert converted(converter, value) is value
    else:
        assert converted(decoder, value) is value
    like = Path(value)
    count = sys.getrefcount(value)
    assert path(like) is value
    assert check(like) == 1
    assert decode(like) == os.fsdecode(value)
    assert converted(converter, like) == os.fsencode(value)
    assert converted(decoder, like) == os.fsdecode(value)
    assert like.calls == 5
    assert sys.getrefcount(value) == count

for value in (Text("a\0b"), Bytes(b"a\0b")):
    assert path(value) is value
    for candidate in (value, Path(value)):
        count = sys.getrefcount(value)
        rejected(converter, candidate, ValueError)
        rejected(decoder, candidate, ValueError)
        fails(ValueError, check, candidate)
        fails(ValueError, decode, candidate)
        assert sys.getrefcount(value) == count


class Disabled:
    __fspath__ = None


class BrokenLookup:
    @property
    def __fspath__(self):
        raise LookupError("lookup")


class BrokenCall:
    def __fspath__(self):
        raise LookupError("call")


for value, cls in [(None, TypeError), (object(), TypeError), (Disabled(), TypeError),
                   (BrokenLookup(), TypeError), (BrokenCall(), LookupError),
                   (Path(42), TypeError), (Path(None), TypeError)]:
    fails(cls, path, value)
    rejected(converter, value, cls)
    rejected(decoder, value, cls)
    fails(cls, check, value)
    fails(cls, decode, value)


# Both converters decrement the strong reference before clearing the
# destination. Observe the numeric address without dereferencing it.
def cleanup_order(fn, base, data):
    output = ptr(1)
    observed = []

    class Result(base):
        def __del__(self):
            observed.append((id(self), output.value))

    class Temporary:
        def __fspath__(self):
            return Result(data)

    source = Temporary()
    assert fn(id(source), output) == 0x20000
    address = output.value
    assert address and address != 1 and not observed
    assert fn(None, output) == 1
    assert observed == [(address, address)]
    assert output.value is None


cleanup_order(converter, bytes, b"raw")
cleanup_order(decoder, str, "decoded")


# A binding descriptor replaces itself on the child class. The
# current invocation must still call the value it just captured.
def switching_path(entry, mode):
    events = []
    values = {
        "text": "x\udcff", "bytes": b"x\xff",
        "text-zero": "x\0y", "bytes-zero": b"x\0y",
        "high": "\ud800",
    }

    class Wrong:
        def __del__(self):
            events.append("drop result")

    class Bound:
        def __call__(self):
            events.append("call")
            if mode == "call":
                raise LookupError("body")
            if mode == "invalid":
                return Wrong()
            return values[mode]

        def __del__(self):
            events.append("drop bound")

    class Switching:
        def __get__(self, obj, owner):
            events.append("get")

            def updated(self):
                events.append("next")
                return "new"

            owner.__fspath__ = updated
            if mode == "get":
                raise LookupError("lookup")
            return Bound()

    class Parent:
        __fspath__ = Switching()

    class Child(Parent):
        pass

    source = Child()
    source.__fspath__ = lambda: "shadowed"
    if mode in ("get", "invalid"):
        fails(TypeError, entry, source)
    elif mode == "call":
        fails(LookupError, entry, source)
    elif entry is not path and mode in ("text-zero", "bytes-zero"):
        fails(ValueError, entry, source)
    elif mode == "high" and entry is check:
        fails(UnicodeEncodeError, entry, source)
    elif entry is check:
        assert entry(source) == 1
    else:
        value = values[mode]
        assert entry(source) == (value if entry is path else os.fsdecode(value))

    if mode == "get":
        assert events == ["get"]
    elif mode == "call":
        # An exception traceback may retain the bound callable.
        assert events[:2] == ["get", "call"]
    else:
        assert events == (["get", "call", "drop bound"] +
                          (["drop result"] if mode == "invalid" else []))
    assert entry(source) == (1 if entry is check else "new")
    assert events.count("next") == 1


for entry in (path, decode, check):
    for mode in ("get", "call", "invalid", "text", "bytes", "text-zero", "bytes-zero", "high"):
        switching_path(entry, mode)
