import ctypes
import math
import sys

lib = ctypes.PyDLL(sys.argv[1])
for fn in (lib.client_float_value, lib.client_long_value, lib.client_real, lib.client_imag):
    fn.argtypes = [ctypes.py_object]
    fn.restype = ctypes.c_double
lib.client_float_error.argtypes = lib.inspect_minus_one.argtypes = [ctypes.py_object]
lib.client_float_error.restype = ctypes.c_void_p
lib.client_imag_retry_error.argtypes = [ctypes.py_object]
lib.client_imag_retry_error.restype = ctypes.c_void_p
lib.inspect_minus_one.restype = ctypes.c_int
lib.client_float_parse.argtypes = [ctypes.py_object]
lib.client_float_parse.restype = ctypes.py_object
for fn in (lib.client_float_info, lib.client_float_max, lib.client_long_min, lib.client_complex_limits):
    fn.argtypes = []
    fn.restype = ctypes.py_object


class Float(float):
    def __float__(self):
        raise AssertionError("unexpected __float__ dispatch")


class IndexOnly:
    def __index__(self):
        return 17


class Components:
    def __complex__(self):
        return 3 - 4j

    def __float__(self):
        raise AssertionError("expected __complex__ to take priority")


failure = RuntimeError("conversion failed")


class Broken:
    def __float__(self):
        raise failure


assert lib.client_float_value(Float(-1)) == -1.0
assert math.copysign(1, lib.client_float_value(-0.0)) == -1
assert lib.client_float_value(IndexOnly()) == 17.0
assert lib.client_long_value(-1) == -1.0
assert lib.client_float_error(-1.0) is None
assert lib.inspect_minus_one(-1.0) == 0
assert lib.inspect_minus_one(Broken()) == 1
for obj in (3 - 4j, Components()):
    assert lib.client_real(obj) == 3.0
    assert lib.client_imag(obj) == -4.0
assert lib.client_real(IndexOnly()) == 17.0
assert lib.client_imag(IndexOnly()) == 0.0
for fn in (lib.client_float_value, lib.client_float_error, lib.client_real, lib.client_imag):
    try:
        fn(Broken())
    except RuntimeError as error:
        assert error is failure
    else:
        raise AssertionError("expected callback failure")

for fn, arg, exception in (
    (lib.client_long_value, 1 << 5000, OverflowError),
    (lib.client_long_value, IndexOnly(), TypeError),
    (lib.client_float_parse, "invalid", ValueError),
):
    try:
        fn(arg)
    except exception:
        pass
    else:
        raise AssertionError(f"expected {exception.__name__}")

for text in ("1.25", b"1.25", memoryview(b"1.25")):
    assert lib.client_float_parse(text) == 1.25
assert lib.client_float_info() == sys.float_info
assert lib.client_float_max() == sys.float_info.max
assert lib.client_long_min() == 0
assert lib.client_complex_limits() == complex(sys.float_info.min, sys.float_info.max)


# PyFloat_FromString reads a sized spelling, independently of any
# __float__ callback on the receiver.
parse = lib.client_float_parse
parse_events = []
render_error = RuntimeError("render")


class Spelling(str):
    def __float__(self):
        raise AssertionError("unexpected numeric conversion")

    def __repr__(self):
        parse_events.append("repr")
        raise render_error


for data, expected in (
    (Spelling(" -1 "), -1.0),
    (b"0_37", 37.0),
    ("\u2003-٤_２\xa0", -42.0),
    (bytearray(b" \t+1_0.5_0e-1_2 \r\n"), 1.05e-11),
    (memoryview(b".1_2"), 0.12),
    (b"+InFiNiTy", math.inf),
    ("-1e500", -math.inf),
):
    result = parse(data)
    assert type(result) is float and result == expected
assert math.isnan(parse(b"-nAn"))
assert parse_events == []

for bad in ("", "\t", ".", "_1", "1_", "1__2", "1_.0", "1._2", "1_e2", "1e+_2",
            "1e2_", "NaN(x)", "iNfinite", "2\x00", "4\x00_2", "1_2\x00 ",
            "٤²\x002", "4\n.5", "1.e+", "In_f", "١_Ⅱ", "0x1p2"):
    try:
        parse(bad)
    except ValueError as error:
        assert repr(bad) in str(error)
    else:
        raise AssertionError(bad)

for bad in ("", "1_", "bad", "1.e+"):
    parse_events.clear()
    try:
        parse(Spelling(bad))
    except RuntimeError as error:
        assert error is render_error and parse_events == ["repr"]
    else:
        raise AssertionError("expected diagnostic callback")


# The private bytes are parsed while the original view remains active.
# Rendering the original object can rewrite its buffer and replace the
# release method. The release error is unraisable on either exit.
export_events = []


class FloatExport:
    def __init__(self, data, render_failure=None):
        self.data = bytearray(data)
        self.render_failure = render_failure

    def __float__(self):
        raise AssertionError("the direct parser should use __buffer__")

    def __buffer__(self, flags):
        export_events.append(("open", flags))
        return memoryview(self.data)

    def __release_buffer__(self, view):
        export_events.append(("old", bytes(view)))
        raise LookupError("release")

    def replacement(self, view):
        export_events.append(("new", bytes(view)))
        if len(view) < 6001:
            raise LookupError("release")

    def __repr__(self):
        export_events.append(("repr", bytes(self.data)))
        if len(self.data) >= 6001:
            self.data[:8] = b"23456789"
        elif self.data != b"\xff":
            self.data[:] = b"1" * len(self.data)
        type(self).__release_buffer__ = type(self).replacement
        if self.render_failure:
            raise self.render_failure
        return "sampled-export"


class FloatRefusal:
    def __buffer__(self, flags):
        export_events.append(("refused", flags))
        raise RuntimeError("no export")


def capture_release(info):
    export_events.append(("unraisable", type(info.exc_value), info.exc_value.args))


old_release = FloatExport.__release_buffer__
old_hook = sys.unraisablehook
unraisable = ("unraisable", LookupError, ("release",))
try:
    sys.unraisablehook = capture_release
    good = FloatExport(b"037")
    assert parse(good) == 37.0
    assert export_events == [("open", 0), ("old", b"037"), unraisable]
    good.data.append(0)
    for data, error in (
        (b"1_", None),
        (b"1e+", RuntimeError("repr of malformed exponent")),
        (b"\xff", RuntimeError("repr of malformed bytes")),
        (b"1" * 6001 + b"\0hidden", None),
    ):
        export_events.clear()
        FloatExport.__release_buffer__ = old_release
        bad = FloatExport(data, error)
        try:
            parse(bad)
        except ValueError as exc:
            assert error is None and "sampled-export" in str(exc)
        except RuntimeError as exc:
            assert error is not None and exc is error
        else:
            raise AssertionError("a changed export should not repair the spelling")
        if len(data) >= 6001:
            expected = b"23456789" + data[8:]
            tail = []
        else:
            expected = data if data == b"\xff" else b"1" * len(data)
            tail = [unraisable]
        assert export_events == [("open", 0), ("repr", data), ("new", expected)] + tail
        bad.data.append(0)

    export_events.clear()
    try:
        parse(FloatRefusal())
    except TypeError as exc:
        assert "FloatRefusal" in str(exc)
    else:
        raise AssertionError("expected a fresh type error")
    assert export_events == [("refused", 0)]
finally:
    FloatExport.__release_buffer__ = old_release
    sys.unraisablehook = old_hook


def check_double_slots():
    import warnings

    events = []

    class Subclass(float):
        def __float__(self):
            events.append("unexpected")
            return 73.5

        def __del__(self):
            events.append("drop-float")

    class BothMethods:
        def __float__(self):
            events.append("float")
            return Subclass(-1)

        def __index__(self):
            raise AssertionError("unexpected index")

    class IndexResult(int):
        def __del__(self):
            events.append("drop-int")

    class IndexReceiver:
        def __index__(self):
            events.append("index")
            return IndexResult(-1)

    direct = Subclass(-8.25)
    assert lib.client_float_value(direct) == -8.25
    assert events == []
    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = lambda *args, **kwargs: events.append("warning")
        for fn, expected in [(lib.client_float_value, -1.0), (lib.client_float_error, None)]:
            events.clear()
            assert fn(BothMethods()) == expected
            assert events == ["float", "warning", "drop-float"]
            events.clear()
            assert fn(IndexReceiver()) == expected
            assert events == ["index", "warning", "drop-int"]
        warnings.simplefilter("error", DeprecationWarning)
        events.clear()
        try:
            lib.client_float_value(BothMethods())
        except DeprecationWarning:
            pass
        else:
            raise AssertionError("expected warning as exception")
        assert events == ["float", "drop-float"]
    # A valid spelling needs a separate parse request.
    try:
        lib.client_float_value("1.25")
    except TypeError:
        pass
    else:
        raise AssertionError("unexpected string conversion")


check_double_slots()

def check_nested_float(entry, failure):
    import warnings

    events = []
    seven = float("7")
    baseline = sys.getrefcount(seven)

    def replacement(self):
        events.append("replacement")
        if failure:
            raise LookupError("nested call")
        return seven

    class Strict(float):
        __float__ = replacement

        def __del__(self):
            events.append("release")

    class Parent:
        def __float__(self):
            events.append("original")
            return Strict(-1)

        def __index__(self):
            raise AssertionError("unexpected index fallback")

    class Child(Parent):
        pass

    x = Child()
    x.__float__ = lambda: 0.0

    def warning(*args, **kwargs):
        events.append("warning")
        Child.__float__ = replacement
        assert float(x) is seven

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = warning
        try:
            result = entry(x)
        except LookupError as error:
            assert failure and str(error) == "nested call"
        else:
            assert not failure
            if entry is lib.client_float_error:
                assert result is None
            else:
                assert result == -1.0
        assert events == ["original", "warning", "replacement", "release"]
        assert sys.getrefcount(seven) == baseline

    strict = Strict(-1)
    events.clear()
    assert lib.client_float_value(strict) == -1.0 and events == []


for nested_entry in (lib.client_float_value, lib.client_float_error):
    check_nested_float(nested_entry, False)
    check_nested_float(nested_entry, True)


def check_complex_methods(mode, first, second=None):
    import warnings

    retry = first is lib.client_imag_retry_error
    events = []
    replacement_value = complex(4, 7)
    baseline = sys.getrefcount(replacement_value)

    def replacement(receiver):
        events.append("replacement")
        return replacement_value

    class Strict(complex):
        def __complex__(self):
            raise AssertionError("unexpected conversion of a complex payload")

        def __del__(self):
            events.append("release result")

    class Invalid:
        def __del__(self):
            events.append("release wrong type")

    class Bound:
        def __call__(self):
            events.append("call")
            if mode == "body":
                raise LookupError("body")
            if mode == "invalid":
                return Invalid()
            return Strict(-1, 2)

        def __del__(self):
            events.append("release callable")
            Child.__complex__ = replacement

    class Descriptor:
        def __get__(self, instance, owner):
            assert owner is Child and instance is obj
            events.append("bind")
            if mode == "getter":
                raise AttributeError("getter", events.count("bind"))
            return Bound()

    class Parent:
        __complex__ = Descriptor()

        def __float__(self):
            raise AssertionError("unexpected fallback")

    class Child(Parent):
        pass

    obj = Child()
    obj.__complex__ = lambda: complex(0, 0)

    def warn(*args, **kwargs):
        assert Child.__dict__["__complex__"] is replacement
        events.append("warning")
        if mode == "warning":
            raise ArithmeticError("warning")

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = warn
        try:
            value = first(obj)
        except AttributeError as error:
            assert mode == "getter" and error.args == ("getter", 2 if retry else 1)
        except LookupError as error:
            assert not retry and mode == "body" and str(error) == "body"
        except TypeError as error:
            assert not retry and mode == "invalid" and "Invalid" in str(error)
        except ArithmeticError as error:
            assert not retry and mode == "warning" and str(error) == "warning"
        else:
            if retry:
                assert mode != "getter" and value is None
            else:
                assert mode == "success"
                assert value == (-1.0 if first is lib.client_real else 2.0)

    expected = ["bind"]
    if mode != "getter":
        expected += ["call", "release callable"]
    if mode == "invalid":
        expected.append("release wrong type")
    if mode in ("warning", "success"):
        expected += ["warning", "release result"]
    if retry and mode != "success":
        expected.append("bind" if mode == "getter" else "replacement")
    assert events == expected, (mode, retry, events)
    assert sys.getrefcount(replacement_value) == baseline
    if not retry and mode != "getter":
        assert second(obj) == (4.0 if second is lib.client_real else 7.0)
        assert events == expected + ["replacement"]
        assert sys.getrefcount(replacement_value) == baseline

    direct = Strict(-1, 2)
    assert lib.client_real(direct) == -1.0 and lib.client_imag(direct) == 2.0


for complex_mode in ("success", "getter", "body", "invalid", "warning"):
    check_complex_methods(complex_mode, lib.client_real, lib.client_imag)
    check_complex_methods(complex_mode, lib.client_imag, lib.client_real)
    check_complex_methods(complex_mode, lib.client_imag_retry_error)


def check_complex_fallback():
    calls = []

    class Real:
        def __float__(self):
            calls.append("convert")
            return -1.0

    real = Real()
    assert lib.client_real(real) == -1.0
    zero = lib.client_imag(real)
    assert zero == 0 and math.copysign(1, zero) == 1
    assert calls == ["convert", "convert"]


check_complex_fallback()


def check_fallback_rebind(fail, retry):
    calls = []

    def replacement(self):
        calls.append("replacement")
        return complex(4, 7)

    class Source:
        def __float__(self):
            calls.append("float")
            Source.__complex__ = replacement
            if fail:
                raise ValueError("failed fallback")
            return -1.0

    source = Source()
    source.__complex__ = lambda: complex(0, 0)
    if retry:
        assert lib.client_imag_retry_error(source) is None
        assert calls == (["float", "replacement"] if fail else ["float"])
    else:
        try:
            zero = lib.client_imag(source)
        except ValueError as error:
            assert fail and str(error) == "failed fallback"
        else:
            assert not fail and zero == 0 and math.copysign(1, zero) == 1
        assert calls == ["float"]
        assert lib.client_real(source) == 4.0
        assert calls == ["float", "replacement"]


def check_imaginary_sentinel():
    calls = []

    class Source:
        def __complex__(self):
            calls.append("only call")
            return complex(7, -1)

    assert lib.client_imag_retry_error(Source()) is None
    assert calls == ["only call"]


for raises in (False, True):
    check_fallback_rebind(raises, False)
    check_fallback_rebind(raises, True)
check_imaginary_sentinel()
