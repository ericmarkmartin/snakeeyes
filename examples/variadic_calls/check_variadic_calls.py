"""The Python callbacks here are real functions, descriptors and tuple subclasses."""
import ctypes as c
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj, text = c.py_object, c.c_char_p


def client(name, *args):
    f = getattr(lib, "client_" + name)
    f.argtypes = obj, *args
    f.restype = obj
    return f


zero = client("zero")
one = client("one", obj)
two = client("two", obj, obj)
method = client("method", obj, obj)
six = client("six")
method_five = client("method_five", obj)
repeated = client("method_repeated", obj)
empty = client("empty", text)
fmt = client("format", text, obj)
pair = client("pair", text, obj, obj)
named = client("named", text, text, obj)


def collect(*args):
    return args


class Payload(tuple):
    def __iter__(self):
        raise AssertionError("tuple storage bypasses the iterator")

    def __len__(self):
        raise AssertionError("tuple storage bypasses len")


a, b = object(), object()
t = Payload((a, b))
assert zero(collect) == empty(collect, b"") == empty(collect, b"()") == ()
assert one(collect, t) == (t,)
assert fmt(collect, b"O", t) == (a, b)
assert fmt(collect, b"(O)", t) == (t,)
assert fmt(collect, b"O", None) == (None,)
assert two(collect, t, t) == pair(collect, b"OO", t, t) == pair(collect, b"(OO)", t, t) == (t, t)
assert one(collect, collect) == (collect,)


class Box:
    def collect(self, *args):
        return (self, *args)

    @property
    def bound(self):
        self.n += 1
        return collect

    @staticmethod
    def bad(*args):
        raise error


error = RuntimeError("call failed")
box = Box()
box.n = 0
assert method(box, "collect", t) == (box, t)
assert method(box, "bound", t) == (t,)
assert named(box, b"collect", b"O", t) == (box, a, b)
assert named(box, b"bound", b"(O)", t) == (t,)
assert box.n == 2

for call in (lambda: method(box, "bad", t), lambda: named(box, b"bad", b"O", t)):
    try:
        call()
    except RuntimeError as exc:
        assert exc is error
    else:
        raise AssertionError("expected callback failure")
for exc_type, call in (
    (AttributeError, lambda: named(box, b"missing", b"O", a)),
    (TypeError, lambda: named(box, b"n", b"O", a)),
    (TypeError, lambda: one(box, a)),
):
    try:
        call()
    except exc_type:
        pass
    else:
        raise AssertionError(exc_type)


def echo(x, y):
    assert x is y is echo
    return x


assert two(echo, echo, echo) is echo


def repeat_self(*args):
    assert len(args) == 6 and all(arg is repeat_self for arg in args)
    return args[0]


assert six(repeat_self) is repeat_self


def aliases(call, count, failure):
    # The getter returns a plain value and installs it as a method.
    # Recording only lengths leaves no extra strong reference in the log.
    events = []

    class Retiring(property):
        def __del__(self):
            events.append("retired")

    def target(*args):
        assert all(arg is original() for arg in args)
        events.append(len(args))
        if failure == "body":
            raise RuntimeError("body")
        return args[0]

    class Replacing:
        @Retiring
        def run(self):
            events.append("lookup")
            type(self).run = target
            if failure == "getter":
                raise RuntimeError("getter")
            return target

    receiver = Replacing()
    original = weakref.ref(receiver)
    try:
        first = call(receiver)
    except RuntimeError as raised:
        assert failure is not None and raised.args == (failure,)
        assert events == ["lookup", "retired"] + ([] if failure == "getter" else [count])
        assert Replacing.run is target
        return
    assert failure is None
    second = call(receiver)
    assert first is second is receiver
    assert events == ["lookup", "retired", count, count + 1]
    del receiver, first
    assert original() is second
    del second
    assert original() is None


for failure in (None, "getter", "body"):
    aliases(lambda x: method(x, "run", x), 1, failure)
    aliases(lambda x: method_five(x, "run"), 5, failure)


def repeated_alias(release_in_c, fail):
    events = []

    def target(*args):
        assert all(arg is original() for arg in args)
        events.append(len(args))
        if fail and len(args) == 6:
            raise ValueError("six")
        return args[0]

    class Switch:
        @property
        def run(self):
            events.append("replace")
            type(self).run = target
            return target

    receiver = Switch()
    original = weakref.ref(receiver)
    # Keep the descriptor alive independently of the class field.
    descriptor = Switch.run
    if not release_in_c:
        first = method_five(receiver, "run")
    try:
        result = (repeated if release_in_c else method_five)(receiver, "run")
    except ValueError as raised:
        assert fail and raised.args == ("six",)
    else:
        assert not fail and result is receiver
        del result
    assert Switch.run is target and descriptor is not target
    assert events == ["replace", 5, 6]
    del receiver
    if not release_in_c:
        assert original() is first
        del first
    assert original() is None


for in_c in (False, True):
    for fail in (False, True):
        repeated_alias(in_c, fail)


def released_after_second(fail):
    events = []

    class First:
        def __del__(self):
            events.append("release")

    def next_call(*args):
        events.append(len(args))
        assert len(args) == 6 and all(arg is receiver for arg in args)
        assert pending() is not None
        if fail == "second":
            raise LookupError("second")
        return receiver

    def first_call(*args):
        nonlocal pending
        events.append(len(args))
        assert len(args) == 5 and all(arg is receiver for arg in args)
        if fail == "first":
            raise LookupError("first")
        value = First()
        pending = weakref.ref(value)
        return value

    class Receiver:
        @property
        def run(self):
            events.append("lookup")
            type(self).run = next_call
            if fail == "lookup":
                raise LookupError("lookup")
            return first_call

    pending = None
    receiver = Receiver()
    try:
        result = repeated(receiver, "run")
    except LookupError as raised:
        assert fail is not None and raised.args == (fail,)
    else:
        assert fail is None and result is receiver
    assert Receiver.run is next_call
    if fail == "lookup":
        assert events == ["lookup"]
    elif fail == "first":
        assert events == ["lookup", 5]
    else:
        assert events == ["lookup", 5, 6, "release"]
        assert pending() is None


for failure in (None, "lookup", "first", "second"):
    released_after_second(failure)
