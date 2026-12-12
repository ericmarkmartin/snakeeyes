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
