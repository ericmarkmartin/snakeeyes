"""Exercise lookup, replacement and cancellation without delivering a signal."""
import ctypes
import sys
import threading

lib = ctypes.PyDLL(sys.argv[1])
number = ctypes.c_ulong
obj = ctypes.py_object


def entry(name, *args):
    fn = getattr(lib, name)
    fn.argtypes = list(args)
    fn.restype = ctypes.c_int
    return fn


cancel = entry("client_cancel", number)
replace = entry("client_replace_and_cancel", number, obj)
inspect = entry("inspect_slots", obj, obj, obj)


class First(Exception):
    pass


class Second(Exception):
    pass


key = threading.get_ident()
assert key != 0 and cancel(0) == 0
assert cancel(key) == 1
before = sys.getrefcount(First), sys.getrefcount(Second)
assert replace(key, First) == 1
assert inspect(First, Second, LookupError("pending"))
assert (sys.getrefcount(First), sys.getrefcount(Second)) == before
