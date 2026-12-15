import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj = c.py_object
ptr = c.POINTER(c.c_int)


def bind(name, args, result=None):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


set_none = bind("client_set_none", [obj])
set_object = bind("client_set_object", [obj, obj])
set_string = bind("client_set_string", [obj, c.c_char_p])
capture = bind("client_capture_object", [obj, obj], obj)
bad_internal = bind("client_bad_internal", [])
given = bind("client_given_matches", [obj, obj], c.c_int)
probe = bind("inspect_set_matches", [obj, obj, ptr, ptr], obj)
builtin = bind("inspect_builtin", [c.c_int, ptr], obj)


def raises(cls, fn, *args):
    try:
        fn(*args)
    except cls as error:
        return error
    raise AssertionError(f"expected {cls.__name__}")


assert raises(ValueError, set_none, ValueError).args == ()
assert raises(ValueError, set_object, ValueError, None).args == ()
assert raises(ValueError, set_object, ValueError, (1, 2)).args == (1, 2)
assert raises(ValueError, set_object, ValueError, [1, 2]).args == ([1, 2],)
assert raises(ValueError, set_string, ValueError, "🐍".encode()).args == ("🐍",)
raises(UnicodeDecodeError, set_string, RuntimeError, b"\xff")
if not hasattr(sys, "gettotalrefcount"):  # The exported function asserts in debug builds.
    raises(SystemError, bad_internal)
for memory, cls in enumerate((TypeError, MemoryError)):
    sentinel = c.c_int()
    assert type(builtin(memory, sentinel)) is cls and sentinel.value == 1

instance = KeyError("original")
assert raises(LookupError, set_object, LookupError, instance) is instance
failure = RuntimeError("constructor failed")


class Broken(Exception):
    def __init__(self):
        raise failure


class Trap(type):
    def __subclasscheck__(cls, obj):
        raise AssertionError("matching must use the real type hierarchy")


class Parent(Exception, metaclass=Trap):
    pass


class Child(Parent):
    pass


for actual in (Child, Child()):
    assert given(actual, Parent) == 1
    assert given(actual, (TypeError, ((), Parent))) == 1
    assert given(actual, (ValueError, ())) == 0
    assert given(actual, ()) == 0

for request, target, expected in (
    (KeyError, (ValueError, (LookupError,)), True),
    (KeyError, ValueError, False),
    (Broken, Broken, False),
    (Broken, RuntimeError, True),
):
    first, second = c.c_int(-1), c.c_int(-1)
    error = probe(request, target, first, second)
    assert first.value == second.value == int(expected)
    if request is Broken:
        assert error is failure
    else:
        assert type(error) is request

try:
    raise ArithmeticError("handled")
except ArithmeticError as context:
    assert raises(ValueError, set_none, ValueError).__context__ is context
    assert sys.exception() is context

# The capture consumes the pending indicator and returns a new reference.
assert capture(LookupError, instance) is instance
assert capture(ValueError, ("a", 3)).args == ("a", 3)
assert capture(ValueError, None).args == ()
assert capture(Broken, None) is failure

# Normalization uses the metaclass hook, while the matching tests above
# consult the actual type hierarchy.
trapped = capture(Parent, Child())
assert type(trapped) is AssertionError
assert trapped.args == ("matching must use the real type hierarchy",)
