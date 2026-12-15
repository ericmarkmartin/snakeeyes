"""The compatibility parser counts Python inputs separately from C arguments."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, fmt, py, integer = c.c_void_p, c.c_char_p, c.py_object, c.c_int


def bind(fn, *args):
    fn.argtypes = (ptr, fmt, *args)
    fn.restype = integer
    return fn


def raises(exc, fn, *args):
    try:
        fn(*args)
    except exc as error:
        return error
    raise AssertionError(exc)


truth = bind(lib.client_single_truth, c.POINTER(integer))
guard = bind(lib.client_single_type, py, c.POINTER(ptr))
pair = bind(lib.client_single_pair, c.POINTER(integer), py, c.POINTER(ptr))
flag, item = integer(12), ptr(42)
calls = []
failure = RuntimeError("predicate")


class Broken:
    def __bool__(self):
        calls.append(self)
        raise failure


broken = Broken()
args = (broken,)
assert truth(id(args), b"p", flag) == 1 and flag.value == 1
assert truth(id(()), b"p", flag) == 1 and flag.value == 0
assert guard(id(args), b"O!:one", tuple, item) == 1 and item.value == id(args)
assert guard(id(None), b"O!", type(None), item) == 1 and item.value == id(None)
assert not calls

item.value, flag.value = 42, 12
raises(TypeError, guard, id(args), b"O!", Broken, item)
raises(TypeError, truth, None, b"p", flag)
raises(SystemError, truth, id(broken), b"|p", flag)
for obj in (id(broken), id(args), None):
    for spec in (b"pO!", b"p|O!", b"|pO!"):
        raises(SystemError, pair, obj, spec, flag, object, item)
assert not calls and item.value == 42 and flag.value == 12
assert raises(RuntimeError, truth, id(broken), b"p", flag) is failure
assert calls == [broken] and flag.value == 12
