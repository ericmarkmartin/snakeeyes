"""Check callback order, tuple identity and borrowed diagnostic strings."""
import ctypes as c
import sys
import types

lib = c.PyDLL(sys.argv[1])


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, args
    return fn


directory = bind("client_directory", c.py_object, c.c_void_p)
alias = bind("client_alias", c.py_object, c.py_object, c.py_object)
name = bind("client_func_name", c.c_char_p, c.py_object)
desc = bind("client_func_desc", c.c_char_p, c.py_object)
first = bind("client_desc_first", c.c_ubyte, c.py_object)


class Failure(Exception):
    pass


def fails(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


def current():
    marker_inside_function = 1
    assert directory(None) == ["marker_inside_function"]


current()
events = []


class Dynamic:
    def __dir__(self):
        events.append("called")
        return iter(["z", "a", "z", "b"])

    def __call__(self):
        raise AssertionError("should not be called")


x = Dynamic()
x.__dir__ = lambda: ["ignored"]
assert directory(id(x)) == ["a", "b", "z", "z"] and events == ["called"]
assert directory(id(None)) == dir(None)


class Raises:
    def __dir__(self):
        raise Failure()


class IterationError:
    def __dir__(self):
        yield "before"
        raise Failure()


class ComparisonError:
    def __dir__(self):
        return [self, self]

    def __lt__(self, other):
        raise Failure()


for broken in (Raises(), IterationError(), ComparisonError()):
    fails(Failure, directory, id(broken))


class Tuple(tuple):
    pass


for origin in (list, x):
    for args in (int, (int, str), Tuple([int, str]), ()):
        before = sys.getrefcount(origin), sys.getrefcount(args)
        value = alias(origin, args)
        assert type(value) is types.GenericAlias and value.__origin__ is origin
        if isinstance(args, tuple):
            assert value.__args__ is args
        else:
            assert value.__args__ == (args,)
        del value
        assert (sys.getrefcount(origin), sys.getrefcount(args)) == before


def original():
    pass


original.__name__ = "π\0tail"
for obj, label, suffix in [
    (original, "π".encode(), b"()"),
    (types.MethodType(original, x), "π".encode(), b"()"),
    (len, b"len", b"()"),
    ([].append, b"append", b"()"),
    (x, b"Dynamic", b" object"),
    (types.MethodType(x, object()), b"Dynamic", b"()"),
    (42, b"int", b" object"),
]:
    assert name(obj) == label
    assert desc(obj) == suffix and first(obj) == suffix[0]

original.__name__ = "\udc00"
fails(UnicodeEncodeError, name, original)
assert desc(original) == b"()"
