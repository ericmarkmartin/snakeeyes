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


class FlagWriter(Source):
    def __init__(self, flag, change):
        self.flag = flag
        self.change = change

    def __release_buffer__(self, view):
        calls.append(("flag", self.flag.value))
        if self.change == "add":
            self.flag.value = 91
        super().__release_buffer__(view)


# Removing the keyword inside __bool__ gives the parser's temporary
# the last reference. Its release can change later duplicate checks.
def releasing_predicate(entry, change, typed):
    calls.clear()
    data[0] = ord("A")
    view, middle, flag = Buffer(), ptr(123), integer(42)
    kwargs = {}

    class Probe:
        def __hash__(self):
            return hash("x")

        def __eq__(self, key):
            calls.append(("probe", key, flag.value, view.obj is not None))
            raise RuntimeError("late comparison")

    class LastOwner:
        def __bool__(self):
            del kwargs["z"]
            calls.append(("test", flag.value, view.obj is not None))
            return True

        def __del__(self):
            calls.append(("last", flag.value, view.obj is not None))
            if change == "add":
                kwargs["x"] = object()
            else:
                kwargs.clear()
                if change == "duplicate":
                    kwargs["x"] = object()
                elif change == "unknown":
                    kwargs["other"] = object()
                elif change == "nonstring":
                    kwargs[7] = object()
                elif change == "probe":
                    kwargs[Probe()] = object()

    if change != "add":
        kwargs["other"] = object()
    kwargs["z"] = LastOwner()
    extra = (int,) if typed else ()
    types = (c.py_object,) if typed else ()
    fmt = b"s*|O!$p:sample" if typed else b"s*|O$p:sample"
    test = bind(getattr(lib, entry + ("_type" if typed else "")), integer, *prefix, *types, *suffix)
    checked = entry == "client_sparse_checked"
    consume = checked or entry == "client_sparse_consume"
    exporter = FlagWriter(flag, change) if consume else source
    args = (exporter,), kwargs, fmt, names, view, *extra, middle, flag
    trace = [("get", 0), ("test", 42, True), ("last", 1, True)]
    if change == "add":
        # The saved count reached zero before the finalizer inserted x.
        assert test(*args) == 1 and set(kwargs) == {"x"}
        if not consume:
            assert calls == trace and view.obj
            raises(BufferError, data.append, 9)
            release(view)
    elif change == "probe":
        error = raises(RuntimeError, test, *args)
        assert str(error) == "late comparison"
        trace.append(("probe", "x", 1, True))
    else:
        error = raises(TypeError, test, *args)
        expected_message = {
            "clear": "invalid keyword argument",
            "duplicate": "and position",
            "unknown": "unexpected keyword argument 'other'",
            "nonstring": "keywords must be strings",
        }[change]
        assert expected_message in str(error), (entry, change, error)
    if consume:
        trace.append(("flag", 1))
    assert calls == trace + [("drop", ord("A"))], calls
    assert flag.value == (91 if consume and not checked and change == "add" else 1)
    assert middle.value == 123 and view.obj is None
    data.append(2)


for entry in ("client_sparse", "inspect_sparse", "client_sparse_consume", "client_sparse_checked"):
    for typed in ((False, True) if entry in ("client_sparse", "inspect_sparse") else (False,)):
        for change in ("add", "clear", "duplicate", "unknown", "nonstring", "probe"):
            releasing_predicate(entry, change, typed)


# Both null and empty kwargs skip z. Even -1 can be a successful
# return when the caller's default is copied before release.
for kwargs in ({}, c.py_object()):
    for default in (17, 0, -1, -(2**31), 2**31 - 1):
        for checked in (False, True):
            calls.clear()
            view, middle, flag = Buffer(), ptr(123), integer(default)
            fn = lib.client_sparse_checked if checked else lib.client_sparse_consume
            ret = fn((FlagWriter(flag, "add"),), kwargs, b"s*|O$p", names, view, middle, flag)
            assert ret == (1 if checked else default)
            assert calls == [("get", 0), ("flag", default), ("drop", ord("A"))]
            assert flag.value == (default if checked else 91)
            assert view.obj is None and middle.value == 123
            data.append(3)
