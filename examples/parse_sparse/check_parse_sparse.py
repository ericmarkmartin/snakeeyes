"""Check keyword holes, a pinned export, truth, and late diagnostics."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, size, integer = c.c_void_p, c.c_ssize_t, c.c_int


class Buffer(c.Structure):
    _fields_ = [
        ("buf", ptr), ("obj", ptr), ("len", size), ("itemsize", size),
        ("readonly", integer), ("ndim", integer), ("format", ptr),
        ("shape", ptr), ("strides", ptr), ("suboffsets", ptr), ("internal", ptr),
    ]


def bind(fn, ret, *args):
    fn.argtypes, fn.restype = args, ret
    return fn


def raises(error, fn, *args):
    try:
        fn(*args)
    except error as problem:
        return problem
    raise AssertionError((fn, args))


prefix = c.py_object, c.py_object, c.c_char_p, c.POINTER(c.c_char_p), c.POINTER(Buffer)
suffix = c.POINTER(ptr), c.POINTER(integer)
names = (c.c_char_p * 4)(b"x", b"y", b"z", None)
release = bind(c.pythonapi.PyBuffer_Release, None, c.POINTER(Buffer))
data = bytearray(b"A")
calls = []


class Source:
    def __buffer__(self, flags):
        calls.append(("get", flags))
        return memoryview(data)

    def __release_buffer__(self, view):
        calls.append(("drop", view[0]))


class Predicate:
    def __init__(self, value):
        self.value = value

    def __bool__(self):
        calls.append("test")
        raises(BufferError, data.append, 1)
        data[0] = ord("B")
        if isinstance(self.value, BaseException):
            raise self.value
        return self.value


source = Source()
for typed in (False, True):
    fmt = b"s*|O!$p" if typed else b"s*|O$p"
    for entry in ("client_sparse", "inspect_sparse"):
        types = (c.py_object,) if typed else ()
        extra = (int,) if typed else ()
        parse = bind(getattr(lib, entry + ("_type" if typed else "")),
                     integer, *prefix, *types, *suffix)
        for duplicate in (False, True):
            for value in (True, False, RuntimeError("truth")):
                calls.clear()
                data[0] = ord("A")
                kwargs = {"z": Predicate(value)}
                if duplicate:
                    kwargs["x"] = object()
                view, middle, flag = Buffer(), ptr(123), integer(42)
                args = (source,), kwargs, fmt, names, view, *extra, middle, flag
                if isinstance(value, BaseException):
                    assert raises(RuntimeError, parse, *args) is value
                    assert flag.value == 42
                elif duplicate:
                    raises(TypeError, parse, *args)
                    assert flag.value == int(value)
                else:
                    assert parse(*args) == 1 and flag.value == int(value)
                    assert calls == [("get", 0), "test"]
                    raises(BufferError, data.append, 1)
                    release(view)
                assert middle.value == 123 and view.obj is None
                assert calls == [("get", 0), "test", ("drop", ord("B"))]
                data.append(2)

        calls.clear()
        item = 9105
        view, middle, flag = Buffer(), ptr(123), integer(42)
        outputs = view, *extra, middle, flag
        assert parse((), {"y": item, "x": data}, fmt, names, *outputs) == 1
        assert middle.value == id(item) and flag.value == 42
        release(view)
        middle.value = 123
        raises(TypeError, parse, (data, item, True), {}, fmt, names, *outputs)
        assert view.obj is None and middle.value == id(item) and flag.value == 42
        data.append(3)
        middle.value = 123
        raises(TypeError, parse, (object(),), {"z": Predicate(True)}, fmt, names, *outputs)
        if typed:
            raises(TypeError, parse, (data, "wrong"), {"z": Predicate(True)},
                   fmt, names, *outputs)
        assert not calls and middle.value == 123 and flag.value == 42
        data.append(4)
