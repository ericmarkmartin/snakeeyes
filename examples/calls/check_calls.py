"""Fixed-arity calls, type introspection, and rich comparison dispatch."""
import ctypes as c
import operator
import sys

lib = c.PyDLL(sys.argv[1])
obj, integer, ptr = c.py_object, c.c_int, c.c_void_p


def bind(name, *args, result=obj):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


noargs = bind("noargs", obj)
call = bind("args", obj, ptr)
kwargs = bind("kwargs", obj, obj, ptr)
get_type = bind("type", obj)
instance = bind("instance", obj, obj, result=integer)
subclass = bind("subclass", obj, obj, result=integer)
subtype = bind("subtype", obj, obj, result=integer)
flags = bind("type_flags", obj, result=c.c_ulong)
name = bind("type_name", obj)
qualname = bind("type_qualname", obj)
fullname = bind("type_fullname", obj)
module = bind("type_module", obj)
compare = bind("compare", obj, obj, integer)
compare_bool = bind("compare_bool", obj, obj, integer, result=integer)
compare_text = bind("compare_text", obj, obj, integer)

events = []
failure = LookupError("callback failed")


def record(*args, **kw):
    events.append((args, kw))
    return record


args, kw = (1, 2), {"key": 3}
assert noargs(record) is call(record, None) is record
assert call(record, id(args)) is kwargs(record, args, None) is record
assert kwargs(record, args, id(kw)) is record
assert events == [((), {}), ((), {}), (args, {}), (args, {}), (args, kw)]


def bad():
    events.append("failed")
    raise failure


try:
    noargs(bad)
except LookupError as error:
    assert error is failure and events.pop() == "failed"
else:
    raise AssertionError("lost callback error")

try:
    noargs(42)
except TypeError:
    pass
else:
    raise AssertionError("called a non-callable")


class Meta(type):
    def __instancecheck__(cls, obj):
        return True

    def __subclasscheck__(cls, sub):
        return True


class Outer:
    class Inner(metaclass=Meta):
        pass


cls = Outer.Inner
assert get_type(cls) is Meta
assert instance(42, cls) == subclass(int, cls) == 1
assert subtype(int, cls) == 0 and subtype(bool, int) == 1
assert flags(cls) == cls.__flags__
assert name(cls) == "Inner" and qualname(cls) == "Outer.Inner"
assert fullname(cls) == "Outer.Inner"
cls.__module__ = "pkg"
assert module(cls) == "pkg" and fullname(cls) == "pkg.Outer.Inner"
cls.__module__ = 42
assert module(cls) == 42 and fullname(cls) == "Outer.Inner"

for code, oracle in enumerate([operator.lt, operator.le, operator.eq,
                               operator.ne, operator.gt, operator.ge]):
    assert compare_text("é", "a", code) is oracle("é", "a")
    assert compare_text(1, 1, code) is NotImplemented
    assert compare_bool(1, 2, code) == oracle(1, 2)


class Reject:
    def __bool__(self):
        raise failure


class Left:
    def __eq__(self, other):
        events.append("eq")
        return Reject()

    def __lt__(self, other):
        events.append("lt")
        return "accepted"


class Right(Left):
    def __gt__(self, other):
        events.append("gt")
        return NotImplemented


events.clear()
a = Left()
assert compare_bool(a, a, 2) == 1 and compare_bool(a, a, 3) == 0 and events == []
assert isinstance(compare(a, a, 2), Reject)
assert compare(a, Right(), 0) == "accepted"
assert events == ["eq", "gt", "lt"]
try:
    compare_bool(a, Left(), 2)
except LookupError as error:
    assert error is failure
else:
    raise AssertionError("lost truth conversion error")

invoke_error = bind("invoke_error", obj, result=ptr)


class Temporary:
    def __del__(self):
        events.append("released")


def callback():
    events.append("invoked")
    return Temporary()


events.clear()
assert invoke_error(callback) is None
assert events == ["invoked", "released"]
try:
    invoke_error(bad)
except LookupError as error:
    assert error is failure
else:
    raise AssertionError("pending exception lost")


def check_reflected(entry, mode):
    trace = []
    failure = ValueError("reflected method")

    class Result:
        def __bool__(self):
            trace.append("bool")
            return False

    result = Result()

    def replacement(self, other):
        assert self is x and other is y
        trace.append("replacement")
        return result

    class Base:
        def __lt__(self, other):
            raise AssertionError("used stale method")

    class Derived(Base):
        def __gt__(self, other):
            assert self is y and other is x
            trace.append("reflected")
            Base.__lt__ = replacement
            if mode == "body":
                raise failure
            return NotImplemented

    class Broken:
        def __get__(self, receiver, owner):
            assert receiver is y and owner is Derived
            trace.append("getter")
            Base.__lt__ = replacement
            raise LookupError("descriptor")

    if mode == "getter":
        Derived.__gt__ = Broken()

    x, y = Base(), Derived()
    y.__gt__ = Base.__lt__
    try:
        answer = entry(x, y, 0)
    except ValueError as error:
        assert mode == "body" and error is failure
        assert trace == ["reflected"]
    else:
        assert mode != "body"
        expected = ["getter" if mode == "getter" else "reflected", "replacement"]
        if entry is compare:
            assert answer is result
        else:
            assert answer == 0
            expected.append("bool")
        assert trace == expected


for entry in compare, compare_bool:
    for mode in "refuse", "body", "getter":
        check_reflected(entry, mode)

# Exact instances bypass a metaclass check. Even a type compared with
# itself can use a custom __subclasscheck__.
actual_name = bind("actual_type_name", ptr)
type_events = []


class Gate(type):
    def __instancecheck__(cls, value):
        type_events.append("instance")
        raise failure

    def __subclasscheck__(cls, value):
        type_events.append("subclass")
        return False


class Guarded(metaclass=Gate):
    pass


class Derived(Guarded):
    pass


assert instance(Guarded(), Guarded) == 1 and type_events == []
assert subclass(Guarded, Guarded) == 0 and subtype(Guarded, Guarded) == 1
try:
    instance(Derived(), Guarded)
except LookupError as error:
    assert error is failure
else:
    raise AssertionError("skipped a metaclass check on a non-exact instance")
assert type_events == ["subclass", "instance"], type_events


class Disguised:
    @property
    def __class__(self):
        type_events.append("attribute")
        return int


pretender = Disguised()
before = sys.getrefcount(Disguised)
# Avoid ctypes' own py_object conversion, which probes __class__.
assert actual_name(id(pretender)) == "Disguised"
assert sys.getrefcount(Disguised) == before
assert type_events == ["subclass", "instance"], type_events
instance.argtypes = [ptr, obj]
try:
    assert instance(id(pretender), int) == 1
    assert instance(id(pretender), (Disguised, Guarded)) == 1
    assert type_events == ["subclass", "instance", "attribute"]
finally:
    instance.argtypes = [obj, obj]
assert instance({}, int | dict) == subclass(dict, int | dict) == 1


class SecondGate(type):
    def __instancecheck__(cls, value):
        raise AssertionError("used a cached second checker")


class Second(metaclass=SecondGate):
    pass


def updated(cls, value):
    type_events.append("second")
    return [value]


class FirstGate(type):
    def __instancecheck__(cls, value):
        type_events.append("first")
        SecondGate.__instancecheck__ = updated
        return False


class First(metaclass=FirstGate):
    pass


type_events.clear()
assert instance({}, (First, (Second, Guarded))) == 1
assert type_events == ["first", "second"]


def check_checker_override(mode):
    trace = []
    value = object()
    failure = RuntimeError(mode)

    class Stale:
        def __get__(self, target, owner):
            raise AssertionError("used a shadowed or stale descriptor")

    class Answer:
        def __init__(self, selected):
            self.selected = selected

        def __bool__(self):
            trace.append(("truth", self.selected))
            if self.selected and mode == "truth":
                raise failure
            return self.selected

        def __del__(self):
            trace.append(("drop answer", self.selected))

    class Checker:
        def __init__(self, selected):
            self.selected = selected

        def __call__(self, arg):
            assert arg is value
            trace.append(("call", self.selected))
            if not self.selected:
                SecondMeta.__instancecheck__ = Bind(True)
            elif mode == "call":
                raise failure
            return Answer(self.selected)

        def __del__(self):
            trace.append(("drop checker", self.selected))

    class Bind:
        def __init__(self, selected):
            self.selected = selected

        def __get__(self, target, owner):
            assert owner is type(target)
            assert target is (Second if self.selected else First)
            trace.append(("bind", self.selected))
            if self.selected and mode == "bind":
                raise failure
            return Checker(self.selected)

    class FirstMeta(type):
        __instancecheck__ = Bind(False)

    class InheritedMeta(type):
        __instancecheck__ = Stale()

    class SecondMeta(InheritedMeta):
        pass

    class First(metaclass=FirstMeta):
        __instancecheck__ = Stale()

    class Second(metaclass=SecondMeta):
        __instancecheck__ = Stale()

    try:
        result = instance(value, (First, (Second, 13)))
    except RuntimeError as error:
        assert mode != "success" and error is failure
        error.__traceback__ = None
    else:
        assert mode == "success" and result == 1

    # In failing calls the traceback may keep an answer or checker
    # alive beyond the C release. The first attempt always succeeds.
    steps = ["bind", "call", "drop checker", "truth", "drop answer"]
    assert trace[:5] == [(step, False) for step in steps], trace
    if mode == "success":
        assert trace[5:] == [(step, True) for step in steps], trace
    else:
        actions = ["bind", "call", "truth"]
        assert [event for event in trace[5:] if not event[0].startswith("drop")] == [
            (step, True) for step in actions[: actions.index(mode) + 1]
        ], trace


for failure_mode in "success", "bind", "call", "truth":
    check_checker_override(failure_mode)


def check_constructor(mode):
    trace = []
    marker = object()
    positional, keywords = (marker,), {"named": marker}
    callback_error = RuntimeError(mode)

    class Watching(type):
        def __instancecheck__(cls, value):
            raise AssertionError("type application should use the actual subtype")

        def __getattribute__(cls, key):
            if key == "__new__":
                trace.append("lookup")
            return super().__getattribute__(key)

    class InvalidAnswer:
        def __init__(self, owner):
            self.owner = owner

        def __del__(self):
            trace.append("release answer")

    def replacement(self, arg, *, named):
        assert type(self) is Child and arg is named is marker
        trace.append("replacement")
        if mode == "invalid":
            return InvalidAnswer(self)
        if mode == "init error":
            raise callback_error

    class Base(metaclass=Watching):
        def __new__(cls, *args, **kw):
            assert cls is Base
            trace.append("new")
            if mode == "foreign":
                assert not args and not kw
                return marker
            assert args == positional and kw == keywords
            if mode == "new error":
                raise callback_error
            Child.__init__ = replacement
            return object.__new__(Child)

        def __call__(self):
            trace.append("self")
            return self

    class Child(Base):
        def __init__(self, *args, **kw):
            raise AssertionError("used the old initializer")

        def __del__(self):
            trace.append("release instance")

    if mode == "foreign":
        assert noargs(Base) is marker
        assert trace == ["lookup", "new"], trace
        return

    try:
        value = kwargs(Base, positional, id(keywords))
    except RuntimeError as error:
        assert error is callback_error and mode in {"new error", "init error"}
        assert trace == ["lookup", "new"] + (["replacement"] if mode == "init error" else [])
        error.__traceback__ = None
    except TypeError as error:
        assert mode == "invalid" and "__init__() should return None" in str(error)
        assert trace == ["lookup", "new", "replacement", "release answer", "release instance"], trace
    else:
        assert mode == "success" and type(value) is Child
        assert noargs(value) is value
        assert trace == ["lookup", "new", "replacement", "self"]
    assert call(type, id(positional)) is object


for constructor_mode in "success", "foreign", "invalid", "new error", "init error":
    check_constructor(constructor_mode)
