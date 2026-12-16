"""Check conversion order, optional arguments, cleanup and path references."""
import ctypes as c
import itertools
import os
import sys

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
obj = c.py_object
cleanup = 0x20000


def bind(suffix, count):
    function = getattr(lib, "client_convert" + suffix)
    function.restype = c.c_int
    function.argtypes = [obj, c.c_char_p] + [ptr, ptr] * count
    return function


one = bind("", 1)
pair = bind("_pair", 2)
triple = bind("_triple", 3)


class Probe(c.Structure):
    _fields_ = [
        ("expected", obj), ("exception", obj), ("events", c.POINTER(c.c_int)),
        ("number", c.c_int), ("code", c.c_int), ("visits", c.c_int), ("valid", c.c_int),
    ]


items = (object(), None, object(), object())
for codes in itertools.product((0, 1, -1, cleanup, cleanup + 1), repeat=3):
    for minimum in range(4):
        fmt = b"O&" * minimum + (b"|" if minimum < 3 else b"") + b"O&" * (3 - minimum)
        for size in range(5):
            events = (c.c_int * 7)()
            error = ValueError("from the converter")
            probes = [Probe(items[i], error, events, i + 1, code, 0, 1)
                      for i, code in enumerate(codes)]
            arguments = [v for p in probes for v in (lib.inspect_converter, c.byref(p))]
            expected = []
            mismatch = not minimum <= size <= 3
            failed = False
            if not mismatch:
                for i, code in enumerate(codes[:size]):
                    expected.append(i + 1)
                    if code == 0:
                        failed = True
                        expected.extend(-j - 1 for j in range(i) if codes[j] == cleanup)
                        break
            try:
                result = triple(items[:size], fmt + b":probe", *arguments)
            except TypeError:
                assert mismatch
            except ValueError as raised:
                assert failed and raised is error
            else:
                assert result == 1 and not mismatch and not failed
            assert events[1:events[0] + 1] == expected
            assert all(p.valid for p in probes)


def failure(kind, function, *args):
    try:
        function(*args)
    except kind as exc:
        return exc
    raise AssertionError(f"expected {kind.__name__}")


# These actual O& callbacks publish an owned PyObject * or leave the
# destination untouched. Only a later failure clears a published slot.
encode, decode = c.pythonapi.PyUnicode_FSConverter, c.pythonapi.PyUnicode_FSDecoder
drop = c.pythonapi.Py_DecRef
drop.argtypes, drop.restype = [ptr], None
x, y = ptr(17), ptr(23)
paths = (encode, c.byref(x), decode, c.byref(y))
failure(TypeError, pair, (), b"O&O&", *paths)
assert (x.value, y.value) == (17, 23)
failure(ValueError, pair, (b"a\0b", b"ok"), b"O&O&", *paths)
assert (x.value, y.value) == (17, 23)
failure(ValueError, pair, (b"ok", "b\0c"), b"O&O&", *paths)
assert (x.value, y.value) == (None, 23)
assert pair(("x",), b"O&|O&", *paths) == 1
assert c.cast(x, obj).value == b"x" and y.value == 23
drop(x)
assert pair(("alpha", b"beta"), b"O&O&", *paths) == 1
assert (c.cast(x, obj).value, c.cast(y, obj).value) == (b"alpha", "beta")
drop(x)
drop(y)
assert one((b"single",), b"O&", decode, c.byref(y)) == 1
assert c.cast(y, obj).value == "single"
drop(y)

trace = []
marker = LookupError("second path")


class Bytes(bytes):
    def __del__(self):
        trace.append("released")


class First:
    def __fspath__(self):
        trace.append("first")
        return Bytes(b"temporary")


class Second:
    def __fspath__(self):
        trace.append("second")
        raise marker


y.value = 23
assert failure(LookupError, pair, (First(), Second()), b"O&O&", *paths) is marker
assert (x.value, y.value) == (None, 23)
assert trace == ["first", "second", "released"]


def repeated_path(shape, mode):
    """The same object is borrowed twice, across a class mutation."""
    first, second, third = ptr(17), ptr(23), ptr(31)
    events = []
    drops = []
    installed = []

    def observe():
        return first.value, second.value, third.value

    class Raw(bytes):
        def __del__(self):
            drops.append(("first", id(self), observe()))

    class Text(str):
        def __del__(self):
            drops.append(("second", id(self), observe()))

    class Original:
        def __get__(self, obj, owner):
            events.append("bind")

            def changed(self):
                events.append("new")
                out = Text("new")
                installed.append((observe(), id(out)))
                return out

            owner.__fspath__ = changed
            if mode == "lookup":
                raise LookupError("lookup")

            def run():
                events.append("call")
                if mode == "body":
                    raise LookupError("body")
                if mode == "bytes":
                    return Raw(b"x\xff")
                return {
                    "text": "x\udcff", "bad": 3, "high": "\ud800",
                    "nul-text": "x\0y", "nul-bytes": b"x\0y",
                }[mode]

            return run

    class Base:
        pass

    if mode != "missing":
        Base.__fspath__ = None if mode == "disabled" else Original()

    class Child(Base):
        pass

    item = Child()
    item.__fspath__ = lambda: "shadow"
    source = {
        "one": (item,), "two": (item, item), "rollback": (item, item, "x\0y"),
        "few": (item,), "wrong": item,
    }[shape]
    fmt = b"O&|O&O&" if shape == "one" else b"O&O&|O&"
    call = (source, fmt, encode, c.byref(first), decode, c.byref(second),
            decode, c.byref(third))
    if shape in ("few", "wrong"):
        failure(TypeError if shape == "few" else SystemError, triple, *call)
        assert (first.value, second.value, third.value) == (17, 23, 31)
        assert not events and not drops
        return

    if mode in ("text", "bytes"):
        if shape == "rollback":
            failure(ValueError, triple, *call)
            assert (first.value, second.value, third.value) == (None, None, 31)
            # Each finalizer observes its own output pointer before
            # clearing. The earlier slot has already been cleared by
            # the time the second result is released.
            [(during_call, second_id)] = installed
            first_id, old_second, old_third = during_call
            assert first_id and first_id != 17
            assert (old_second, old_third) == (23, 31)
            expected = []
            if mode == "bytes":
                expected.append(("first", first_id, (first_id, second_id, 31)))
            expected.append(("second", second_id, (None, second_id, 31)))
            assert drops == expected
        else:
            assert triple(*call) == 1
            assert c.cast(first, obj).value == b"x\xff" and third.value == 31
            if shape == "one":
                assert second.value == 23
            else:
                assert c.cast(second, obj).value == "new"
                drop(second)
            drop(first)
        assert events == ["bind", "call"] + ([] if shape == "one" else ["new"])
    else:
        kind = {"body": LookupError, "nul-text": ValueError, "nul-bytes": ValueError,
                "high": UnicodeEncodeError}.get(mode, TypeError)
        failure(kind, triple, *call)
        assert (first.value, second.value, third.value) == (17, 23, 31)
        if mode in ("missing", "disabled"):
            assert not events
            return
        assert events == (["bind"] if mode == "lookup" else ["bind", "call"])

    # Even a failure after installation keeps the new class member.
    assert os.fspath(item) == "new"
    assert events[-1] == "new"


for scenario in ("one", "two", "rollback", "few", "wrong"):
    for mode in ("text", "bytes", "bad", "body", "lookup", "disabled", "missing",
                 "high", "nul-text", "nul-bytes"):
        repeated_path(scenario, mode)
