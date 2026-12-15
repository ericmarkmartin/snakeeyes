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
