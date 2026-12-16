"""Conversion precedence, radix validation, and conditional overflow."""
import ctypes
import sys
import warnings

lib = ctypes.PyDLL(sys.argv[1])
for fn in (lib.client_long, lib.client_long_retry, lib.client_float, lib.client_index):
    fn.argtypes = [ctypes.py_object]
    fn.restype = ctypes.py_object
lib.client_to_base.argtypes = [ctypes.py_object, ctypes.c_int]
lib.client_to_base.restype = ctypes.py_object
lib.client_base_roundtrip.argtypes = [ctypes.py_object, ctypes.c_int]
lib.client_base_roundtrip.restype = ctypes.py_object
lib.client_number_ssize.argtypes = [ctypes.py_object, ctypes.c_void_p]
lib.client_number_ssize.restype = ctypes.c_ssize_t


class Index:
    def __index__(self):
        return -24


class Both(Index):
    def __int__(self):
        return 31

    def __float__(self):
        return 1.25


assert lib.client_long("21") == 21
assert lib.client_float("2.5") == 2.5
assert lib.client_long(Index()) == lib.client_float(Index()) == -24
assert lib.client_long(Both()) == 31
assert lib.client_float(Both()) == 1.25
assert lib.client_index(Both()) == -24
assert type(lib.client_index(True)) is int
for radix, oracle in [(2, bin), (8, oct), (10, str), (16, hex)]:
    assert lib.client_to_base(Both(), radix) == oracle(-24)

failure = OverflowError("callback overflow")


class Broken:
    def __index__(self):
        raise failure


try:
    lib.client_to_base(Broken(), 3)
except SystemError:
    pass
else:
    raise AssertionError("invalid radix accepted")

for cls in (None, id(IndexError)):
    assert lib.client_number_ssize(-1, cls) == -1
    try:
        lib.client_number_ssize(Broken(), cls)
    except OverflowError as error:
        assert error is failure
    else:
        raise AssertionError("lost index exception")

for n, bound in [(2**100, sys.maxsize), (-(2**100), -sys.maxsize - 1)]:
    assert lib.client_number_ssize(n, None) == bound
    try:
        lib.client_number_ssize(n, id(IndexError))
    except IndexError:
        pass
    else:
        raise AssertionError("missing caller-selected exception")


for fn, obj in [(lib.client_long, 1 << 97), (lib.client_index, 1 << 98), (lib.client_float, 3.25)]:
    before = sys.getrefcount(obj)
    result = fn(obj)
    assert result is obj and sys.getrefcount(obj) == before + 1
    del result
    assert sys.getrefcount(obj) == before


class LargeIndex:
    def __init__(self):
        self.calls = 0

    def __index__(self):
        self.calls += 1
        return 1 << 140


source = LargeIndex()
assert lib.client_number_ssize(source, None) == sys.maxsize
assert source.calls == 1


# The receiver can change its class while constructing a temporary.
# Overflow diagnostics use the class after the callback. The temporary
# is released only after formatting the replacement exception.
events = []


class Temporary(int):
    def __del__(self):
        events.append(("drop", int(self)))


class AfterIndex:
    pass


class BeforeIndex:
    def __init__(self, n):
        self.n = n

    def __index__(self):
        events.append(("index", self.n))
        self.__class__ = AfterIndex
        return Temporary(self.n)


class ChosenError(Exception):
    def __init__(self, message):
        events.append(("constructed", message))
        super().__init__(message)


constructor_error = LookupError("replacement failed")


class RejectedError(Exception):
    def __new__(cls, message):
        events.append(("rejected", message))
        raise constructor_error


def convert_size(n, cls):
    events.clear()
    return lib.client_number_ssize(BeforeIndex(n), id(cls) if cls else None)


message = "cannot fit 'AfterIndex' into an index-sized integer"
with warnings.catch_warnings():
    warnings.simplefilter("ignore", DeprecationWarning)
    for cls in (None, ChosenError, RejectedError):
        for n in (-sys.maxsize - 1, -1, sys.maxsize):
            assert convert_size(n, cls) == n
            assert events == [("index", n), ("drop", n)]

    for n, bound in ((-(2**90), -sys.maxsize - 1), (2**90, sys.maxsize)):
        assert convert_size(n, None) == bound
        assert events == [("index", n), ("drop", n)]

        try:
            convert_size(n, ChosenError)
        except ChosenError as error:
            assert str(error) == message
        else:
            raise AssertionError("missing formatted replacement")
        assert events == [("index", n), ("constructed", message), ("drop", n)]

        try:
            convert_size(n, RejectedError)
        except LookupError as error:
            assert error is constructor_error
        else:
            raise AssertionError("constructor exception lost")
        assert events == [("index", n), ("rejected", message), ("drop", n)]

    warnings.simplefilter("error", DeprecationWarning)
    for cls in (None, ChosenError):
        try:
            convert_size(2**90, cls)
        except DeprecationWarning:
            pass
        else:
            raise AssertionError("warning promoted during index acquisition")
        assert events == [("index", 2**90), ("drop", 2**90)]


# Integer formatting is unbounded by C machine words. Decimal conversion
# can dispatch to Python on large inputs, after acquiring an index value.
for radix, oracle in ((2, bin), (8, oct), (10, str), (16, hex)):
    for n in (0, 1, -1, (1 << 145) + 255, -((1 << 145) + 255)):
        text = lib.client_to_base(n, radix)
        assert text == oracle(n)
        assert text.isascii() and "\0" not in text
        assert int(text, 0) == n
        assert lib.client_base_roundtrip(n, radix) == n


class Spoofed(int):
    def __index__(self):
        raise AssertionError("direct integer dispatched __index__")

    def __int__(self):
        raise AssertionError("copy used Python __int__")


subclass = Spoofed(-(2**145))
normalized = lib.client_index(subclass)
assert type(normalized) is int and normalized == -(2**145)
assert lib.client_to_base(subclass, 16) == hex(-(2**145))


def check_decimal_dispatch():
    import _pylong

    shift = 1000 * sys.int_info.bits_per_digit
    saved = _pylong.int_to_decimal_string
    limit = sys.get_int_max_str_digits()

    def patched(arg):
        assert type(arg) is Temporary
        events.append(("helper", int(arg)))
        return "x\0y"

    def invalid(arg):
        events.append(("invalid", int(arg)))
        return 7

    class ReplacingIndex(BeforeIndex):
        def __index__(self):
            _pylong.int_to_decimal_string = self.replacement
            return super().__index__()

    def convert(n, base=10, replacement=patched):
        events.clear()
        _pylong.int_to_decimal_string = saved
        receiver = ReplacingIndex(n)
        receiver.replacement = replacement
        return lib.client_to_base(receiver, base)

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        try:
            sys.set_int_max_str_digits(0)
            n = (1 << shift) - 1
            assert convert(n) == str(n)
            assert events == [("index", n), ("drop", n)]
            for n in (1 << shift, -(1 << shift)):
                assert convert(n, 16) == hex(n)
                assert events == [("index", n), ("drop", n)]
                assert convert(n) == "x\0y"
                assert events == [("index", n), ("helper", n), ("drop", n)]
                try:
                    convert(n, replacement=invalid)
                except TypeError:
                    pass
                else:
                    raise AssertionError("non-string helper result accepted")
                assert events == [("index", n), ("invalid", n), ("drop", n)]

            sys.set_int_max_str_digits(sys.int_info.str_digits_check_threshold)
            try:
                convert(n)
            except ValueError:
                pass
            else:
                raise AssertionError("digit limit did not reject before helper")
            assert events == [("index", n), ("drop", n)]

            events.clear()
            normalized = lib.client_index(BeforeIndex(n))
            assert type(normalized) is int and normalized == n
            assert events == [("index", n), ("drop", n)]
        finally:
            _pylong.int_to_decimal_string = saved
            sys.set_int_max_str_digits(limit)


check_decimal_dispatch()


# Parsing happens after index cleanup, with the formatted object still
# rooted. Exercise both callback points and every failure continuation.
def check_roundtrip():
    import _pylong

    try:
        lib.client_base_roundtrip(Broken(), 16)
    except OverflowError as error:
        assert error is failure
    else:
        raise AssertionError("lost index exception on composed path")

    trace = []
    source = 1 << (1000 * sys.int_info.bits_per_digit)
    spelling = _pylong.int_to_decimal_string
    parsing = _pylong.int_from_string
    limit = sys.get_int_max_str_digits()

    class Text(str):
        def __del__(self):
            trace.append("text released")

    def parse(s):
        assert s == "1" * 6001
        trace.append("parse")
        return 37

    class Value(int):
        def __del__(self):
            trace.append("index released")
            _pylong.int_from_string = parse

    class Receiver:
        def __index__(self):
            trace.append("index")
            return Value(source)

    def run(data):
        def render(n):
            assert type(n) is Value
            trace.append("format")
            return Text(data)

        _pylong.int_to_decimal_string = render
        _pylong.int_from_string = parsing
        trace.clear()
        return lib.client_base_roundtrip(Receiver(), 10)

    sequence = ["index", "format", "index released"]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        try:
            sys.set_int_max_str_digits(0)
            assert run("1" * 6001) == 37
            assert trace == sequence + ["parse", "text released"]
            assert run("0xff\0ignored") == 255
            assert trace == sequence + ["text released"]
            for data, problem in (("\ud800", UnicodeEncodeError), ("bad", ValueError)):
                try:
                    run(data)
                except problem:
                    pass
                else:
                    raise AssertionError("lost conversion or parse exception")
                assert trace == sequence + ["text released"]
        finally:
            _pylong.int_to_decimal_string = spelling
            _pylong.int_from_string = parsing
            sys.set_int_max_str_digits(limit)


check_roundtrip()


# The helper can return the original receiver. That second root has to
# survive cleanup of the __index__ result, even for a str subclass.
def check_spelling_alias():
    import _pylong

    saved = _pylong.int_to_decimal_string
    limit = sys.get_int_max_str_digits()
    large = 1 << (1000 * sys.int_info.bits_per_digit)
    history = []

    class Value(int):
        def __del__(self):
            history.append("drop")

    class Spelling(str):
        def __index__(self):
            history.append("index")
            _pylong.int_to_decimal_string = replacement
            return Value(large)

    def replacement(n):
        assert type(n) is Value and n == large
        history.append("render")
        return original

    original = Spelling("0xff\0y")
    before = sys.getrefcount(original)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        try:
            sys.set_int_max_str_digits(0)
            result = lib.client_to_base(original, 10)
            assert result is original
            assert history == ["index", "render", "drop"]
            assert sys.getrefcount(original) == before + 1
            del result
            assert sys.getrefcount(original) == before

            history.clear()
            _pylong.int_to_decimal_string = saved
            assert lib.client_base_roundtrip(original, 10) == 255
            assert history == ["index", "render", "drop"]
            assert sys.getrefcount(original) == before

            history.clear()
            exact = lib.client_index(original)
            assert type(exact) is int and exact == large
            assert history == ["index", "drop"]
            start = sys.getrefcount(exact)
            first = lib.client_index(exact)
            second = lib.client_index(exact)
            assert first is second is exact
            assert sys.getrefcount(exact) == start + 2
            del first, second
            assert sys.getrefcount(exact) == start

            history.clear()
            warnings.simplefilter("error", DeprecationWarning)
            try:
                lib.client_to_base(original, 10)
            except DeprecationWarning:
                pass
            else:
                raise AssertionError("formatting bypassed a promoted warning")
            assert history == ["index", "drop"]
        finally:
            _pylong.int_to_decimal_string = saved
            sys.set_int_max_str_digits(limit)


check_spelling_alias()


def check_long_methods():
    log = []
    number = 1 << 180

    class Integer(int):
        def __del__(self):
            log.append("drop")

    class BothSlots(int):
        def __int__(self):
            log.append("int")
            return Integer(number)

        def __index__(self):
            raise AssertionError("index override called on an integer")

    value = BothSlots(17)
    assert lib.client_index(value) == 17
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always", DeprecationWarning)
        exact = lib.client_long(value)
        assert type(exact) is int and exact == number
        assert log == ["int", "drop"]
        assert len(seen) == 1 and "__int__" in str(seen[0].message)
        log.clear()
        warnings.simplefilter("error", DeprecationWarning)
        try:
            lib.client_long(value)
        except DeprecationWarning:
            pass
        else:
            raise AssertionError("lost int warning")
        assert log == ["int", "drop"]

    class Invalid(Index):
        def __int__(self):
            log.append("invalid")
            return self.Result()

        class Result(Index):
            def __del__(self):
                log.append("rejected")

    log.clear()
    try:
        lib.client_long(Invalid())
    except TypeError as error:
        assert "__int__" in str(error)
    else:
        raise AssertionError("invalid __int__ fell through to __index__")
    assert log == ["invalid", "rejected"]

    class Integral:
        def __trunc__(self):
            log.append("trunc")
            return Integer(number)

    log.clear()
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always", DeprecationWarning)
        exact = lib.client_long(Integral())
        assert type(exact) is int and exact == number
        assert log == ["trunc", "drop"]
        assert len(seen) == 1 and "__trunc__" in str(seen[0].message)


# The warning mutates the class after descriptor lookup. The callable
# returned earlier must run, and its destructor installs __index__ on
# the result before the integer check.
def check_trunc_capture(first_call):
    log = []

    def newly_installed(self):
        log.append("index")
        return 91

    class Temporary:
        def __del__(self):
            log.append("release")

    class Bound:
        def __call__(self):
            log.append("call")
            return Temporary()

        def __del__(self):
            log.append("unbind")
            Temporary.__index__ = newly_installed

    class Descriptor:
        def __get__(self, instance, owner):
            log.append("bind")
            return Bound()

    class Input(str):
        __trunc__ = Descriptor()

    def warn(message, category, *args, **kwargs):
        assert category is DeprecationWarning
        assert "__trunc__" in str(message)
        log.append("warn")
        Input.__trunc__ = lambda self: 72

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = warn
        assert first_call(Input("58")) == 91
        assert log == ["bind", "warn", "call", "unbind", "index", "release"]
        log.clear()
        assert lib.client_long(Input("58")) == 72
        assert log == ["warn"]
        log.clear()
        Input.__trunc__ = Descriptor()
        warnings.simplefilter("error", DeprecationWarning)
        try:
            lib.client_long(Input("58"))
        except DeprecationWarning:
            pass
        else:
            raise AssertionError("trunc warning did not interrupt the call")
        assert log == ["bind", "unbind"]

    marker = AttributeError("not a missing slot")

    class BrokenDescriptor:
        def __get__(self, instance, owner):
            raise marker

    Input.__trunc__ = BrokenDescriptor()
    try:
        lib.client_long(Input("58"))
    except AttributeError as error:
        assert error is marker
    else:
        raise AssertionError("descriptor failure fell through to the parser")
    del Input.__trunc__
    assert lib.client_long(Input("58")) == 58


def check_long_input():
    import _pylong

    def formats(s):
        payload = s.encode()
        return s, payload, bytearray(payload), memoryview(payload)

    for value in formats("51\0hidden"):
        try:
            lib.client_long(value)
        except ValueError:
            pass
        else:
            raise AssertionError("long parser ignored an embedded NUL")

    class Large(int):
        pass

    answer = Large(1 << 145)
    saved = _pylong.int_from_string
    limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(0)
        _pylong.int_from_string = lambda _: answer
        before = sys.getrefcount(answer)
        for value in formats("1" * 6001):
            result = lib.client_long(value)
            assert result is answer and sys.getrefcount(answer) == before + 1
            del result
            assert sys.getrefcount(answer) == before
    finally:
        _pylong.int_from_string = saved
        sys.set_int_max_str_digits(limit)


check_long_methods()
check_trunc_capture(lib.client_long)
check_trunc_capture(lib.client_long_retry)
check_long_input()


# A static method keeps the implicit receiver out of a failing body’s
# traceback so its last reference can go away inside PyNumber_Long.
def check_trunc_failure(stage, retry=False):
    log = []
    marker = LookupError(stage)

    def index():
        log.append("index")
        raise marker

    class Temporary:
        def __del__(self):
            log.append("release")

    class Bound:
        @staticmethod
        def __call__():
            log.append("call")
            if stage == "body":
                raise marker
            return Temporary()

        def __del__(self):
            log.append("unbind")
            if stage != "invalid":
                Temporary.__index__ = staticmethod(index)

    class Descriptor:
        def __get__(self, instance, owner):
            log.append("bind")
            return Bound()

    class Input:
        __trunc__ = Descriptor()

    def warn(message, category, *args, **kwargs):
        log.append("warn")
        Input.__trunc__ = lambda self: 72

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = warn
        try:
            if retry:
                result = lib.client_long_retry(Input())
            else:
                lib.client_long(Input())
        except LookupError as error:
            assert stage in ("index", "body") and error is marker
        except TypeError as error:
            assert stage == "invalid" and "__trunc__" in str(error)
        else:
            assert retry and result == 72
        suffix = {"body": [], "index": ["index", "release"], "invalid": ["release"]}
        expected = ["bind", "warn", "call", "unbind"] + suffix[stage]
        assert log == expected + (["warn"] if retry else [])


for failure_stage in ("body", "invalid", "index"):
    check_trunc_failure(failure_stage)
    check_trunc_failure(failure_stage, retry=True)


def check_retry(rebind):
    log = []

    class Recoverable(LookupError):
        def __del__(self):
            log.append("clear")
            if rebind:
                Receiver.__trunc__ = lambda self: 72

    class Descriptor:
        def __get__(self, instance, owner):
            log.append("get")
            raise Recoverable()

    class Receiver:
        __trunc__ = Descriptor()

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        if rebind:
            assert lib.client_long_retry(Receiver()) == 72
            assert log == ["get", "clear"]
        else:
            try:
                lib.client_long_retry(Receiver())
            except Recoverable:
                assert log == ["get", "clear", "get"]
            else:
                raise AssertionError("second exception did not escape")


def check_retry_bound():
    events = []
    answer = 1 << 167

    class Success:
        def __int__(self):
            events.append("success")
            return answer

    class Temporary:
        def __call__(self):
            raise AssertionError("call bypassed a promoted warning")

        def __del__(self):
            events.append("drop")

    class Descriptor:
        def __get__(self, instance, owner):
            events.append("bind")
            return Temporary()

    class Receiver:
        __trunc__ = Descriptor()

    count = sys.getrefcount(answer)
    result = lib.client_long_retry(Success())
    assert result is answer and sys.getrefcount(answer) == count + 1
    del result
    assert sys.getrefcount(answer) == count
    with warnings.catch_warnings():
        warnings.simplefilter("error", DeprecationWarning)
        try:
            lib.client_long_retry(Receiver())
        except DeprecationWarning:
            assert events == ["success", "bind", "drop", "bind", "drop"]
        else:
            raise AssertionError("retry concealed a second promoted warning")


check_retry(rebind=False)
check_retry(rebind=True)
check_retry_bound()


# The sized parser checks the C end pointer. An already reported syntax
# error is replaced, while an unset end pointer preserves the worker error.
def check_long_diagnostics():
    import _pylong

    events = []
    marker = LookupError("repr")
    failed = RuntimeError("decimal worker")

    class Source(str):
        def __repr__(self):
            events.append("repr")
            raise marker

    class Partial(int):
        def __del__(self):
            events.append("drop")

    def parse(digits):
        events.append("parse")
        assert digits == raw
        return Partial(1 << 146)

    def refuse(digits):
        events.append("refuse")
        raise failed

    def raises(value, expected, seen):
        events.clear()
        try:
            lib.client_long(value)
        except Exception as error:
            if isinstance(expected, type):
                assert type(error) is expected
            else:
                assert error is expected
        else:
            raise AssertionError("accepted an invalid or partial decimal input")
        assert events == seen

    raises(Source("12\0hidden"), marker, ["repr"])
    raises(Source("abc"), marker, ["repr"])
    raises(b"\xff", ValueError, [])
    raw = "1" * 6001
    saved = _pylong.int_from_string
    limit = sys.get_int_max_str_digits()
    try:
        _pylong.int_from_string = refuse
        sys.set_int_max_str_digits(640)
        raises(Source(raw), ValueError, [])
        sys.set_int_max_str_digits(0)
        raises(Source(raw), failed, ["refuse"])
        _pylong.int_from_string = parse
        malformed = raw + "\0suffix"
        raises(Source(malformed), marker, ["parse", "drop", "repr"])
        data = malformed.encode()
        for value in (data, bytearray(data), memoryview(data)):
            raises(value, ValueError, ["parse", "drop"])
    finally:
        _pylong.int_from_string = saved
        sys.set_int_max_str_digits(limit)


check_long_diagnostics()


def check_decimal_characters():
    # Mixed non-ASCII whitespace, sign, Arabic-Indic and fullwidth digits.
    assert lib.client_long("\u2003-\u0664_\uff12\u00a0") == -42
    assert lib.client_long("\U0001fbf1\u0968") == 12
    for value in ("\u0664\u00b22", "\x1f\u0664", "\u0664\0\u0665", "\ud800"):
        try:
            lib.client_long(value)
        except ValueError:
            pass
        else:
            raise AssertionError(f"invalid literal accepted {value!r}")

    class Partial(str):
        def __repr__(self):
            return "from the original input"

    try:
        lib.client_long(Partial("\u0664\u00b22"))
    except ValueError as error:
        assert "from the original input" in str(error)
    else:
        raise AssertionError("accepted digits before an invalid Unicode character")


check_decimal_characters()


def check_buffer_conversion():
    events = []
    failure = LookupError("acquisition")

    class Source:
        def __buffer__(self, flags):
            events.append(("get", flags))
            if self.data is None:
                raise failure
            view = memoryview(self.data)
            self.identity = id(view)
            return view

        def __release_buffer__(self, view):
            events.append(("release", id(view) == self.identity))
            raise BufferError("release")

    source = Source()
    source.data = None
    try:
        lib.client_long(source)
    except TypeError as error:
        assert "Source" in str(error)
    else:
        raise AssertionError("buffer acquisition error was not replaced")
    assert events == [("get", 0)]

    previous = sys.unraisablehook
    try:
        sys.unraisablehook = lambda unraised: events.append(type(unraised.exc_value))
        for data, result in ((b"037", 37), (b"3\0x", None), (b"\xff", None), (b"", None)):
            events.clear()
            source.data = bytearray(data)
            try:
                value = lib.client_long(source)
            except ValueError:
                assert result is None
            else:
                assert value == result
            assert events == [("get", 0), ("release", True), BufferError]
            source.data.append(0)
    finally:
        sys.unraisablehook = previous


def check_buffer_snapshot():
    import _pylong

    events = []

    class Source:
        def __buffer__(self, flags):
            events.append(("get", flags))
            return memoryview(payload)

        def __release_buffer__(self, view):
            events.append("original")

    class Partial(int):
        def __del__(self):
            events.append("drop")
            Source.__release_buffer__ = replacement

    def replacement(self, view):
        events.append(("replacement", bytes(view[:8])))

    def helper(digits):
        events.append(("helper", digits[:8]))
        payload[:8] = b"23456789"
        return Partial(1 << 146)

    payload = bytearray(b"1" * 6001 + b"\0hidden")
    saved = _pylong.int_from_string
    limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(0)
        _pylong.int_from_string = helper
        try:
            lib.client_long(Source())
        except ValueError as error:
            assert "b'11111111" in str(error)
        else:
            raise AssertionError("the copied input contains a zero")
        assert events == [
            ("get", 0), ("helper", "11111111"), "drop", ("replacement", b"23456789")
        ]
        payload.append(0)

        events.clear()
        marker = LookupError("failed arithmetic helper")

        def failed(digits):
            events.append(("helper", digits[:8]))
            payload[:8] = b"23456789"
            raise marker

        def release(self, view):
            events.append(("original", bytes(view[:8])))

        Source.__release_buffer__ = release
        _pylong.int_from_string = failed
        payload = bytearray(b"1" * 6001)
        try:
            lib.client_long(Source())
        except LookupError as error:
            assert error is marker
        else:
            raise AssertionError("the helper error did not escape")
        assert events == [("get", 0), ("helper", "11111111"), ("original", b"23456789")]
        payload.append(0)
    finally:
        _pylong.int_from_string = saved
        sys.set_int_max_str_digits(limit)


check_buffer_conversion()
check_buffer_snapshot()


def check_float_slots():
    events = []
    exact = float("73.5")

    class Override(float):
        def __float__(self):
            events.append("float")
            return exact

        def __index__(self):
            raise AssertionError("float has priority")

    class Derived(float):
        def __del__(self):
            events.append("drop-float")

    class Receiver:
        def __float__(self):
            events.append("original")
            return Derived(-1.0)

        def __index__(self):
            raise AssertionError("a present float slot cannot be skipped")

    def replacement(self):
        events.append("replacement")
        return exact

    class Invalid:
        def __del__(self):
            events.append("drop-invalid")

    class BadFloat:
        def __float__(self):
            self.__class__ = Changed
            return Invalid()

    class Changed:
        pass

    class IndexTemporary(int):
        def __del__(self):
            events.append("drop-int")

    class Indexed:
        def __init__(self, value):
            self.value = value

        def __index__(self):
            events.append("index")
            return IndexTemporary(self.value)

    assert lib.client_float(Override(-1.0)) is exact
    assert events == ["float"]
    events.clear()

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)

        def observe(message, category, *args, **kwargs):
            assert category is DeprecationWarning
            events.append("warning")
            Receiver.__float__ = replacement

        warnings.showwarning = observe
        receiver = Receiver()
        original = Receiver.__float__
        value = lib.client_float(receiver)
        assert type(value) is float and value == -1.0
        assert events == ["original", "warning", "drop-float"]
        assert lib.client_float(receiver) is exact
        assert events[-1] == "replacement"

        events.clear()
        Receiver.__float__ = original
        stopped = ArithmeticError("warning raised")

        def stop(message, category, *args, **kwargs):
            events.append("stop")
            raise stopped

        warnings.showwarning = stop
        try:
            lib.client_float(receiver)
        except ArithmeticError as exc:
            assert exc is stopped
        else:
            raise AssertionError("warning failure was swallowed")
        assert events == ["original", "stop", "drop-float"]

        events.clear()
        warnings.showwarning = observe
        assert lib.client_float(Indexed(-1)) == -1.0
        assert events == ["index", "warning", "drop-int"]
        events.clear()
        try:
            lib.client_float(Indexed(1 << 5000))
        except OverflowError:
            pass
        else:
            raise AssertionError("missing integer conversion error")
        assert events == ["index", "warning", "drop-int"]

    events.clear()
    try:
        lib.client_float(BadFloat())
    except TypeError as exc:
        assert "Changed.__float__" in str(exc) and "Invalid" in str(exc)
    else:
        raise AssertionError("accepted a non-float")
    assert events == ["drop-invalid"]
    assert lib.client_float("\u2003-٤_２\xa0") == -42.0


check_float_slots()

def check_float_reentry(mode):
    events = []
    seven = float("7")
    baseline = sys.getrefcount(seven)

    class WarningFailure(Exception):
        pass

    class NestedFailure(Exception):
        pass

    def replacement(self):
        events.append("replacement")
        if mode == "nested failure":
            raise NestedFailure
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

    target = Child()
    target.__float__ = lambda: 0.0

    def warning(*args, **kwargs):
        events.append("warning")
        Child.__float__ = replacement
        if mode == "warning failure":
            raise WarningFailure
        nested = lib.client_float(target)
        assert nested is seven
        assert sys.getrefcount(seven) == baseline + 1
        del nested
        assert sys.getrefcount(seven) == baseline

    with warnings.catch_warnings():
        warnings.simplefilter("always", DeprecationWarning)
        warnings.showwarning = warning
        try:
            outer = lib.client_float(target)
        except WarningFailure:
            assert mode == "warning failure"
        except NestedFailure:
            assert mode == "nested failure"
        else:
            assert mode == "success"
            assert type(outer) is float and outer == -1.0
        expected = ["original", "warning"]
        if mode != "warning failure":
            expected.append("replacement")
        assert events == expected + ["release"]
        assert sys.getrefcount(seven) == baseline
        if mode != "nested failure":
            subsequent = lib.client_float(target)
            assert subsequent is seven
            assert events == expected + ["release", "replacement"]
            del subsequent
            assert sys.getrefcount(seven) == baseline


for callback_mode in ("success", "warning failure", "nested failure"):
    check_float_reentry(callback_mode)
