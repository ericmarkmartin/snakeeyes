"""The Python callbacks here are real functions, descriptors and tuple subclasses."""
import ctypes as c
import sys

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
