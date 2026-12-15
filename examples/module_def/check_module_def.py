"""Immortal headers, stable identity, fresh indices and exception preservation."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
pointer = c.c_void_p
record = lib.inspect_record
record.argtypes = (c.c_int,)
record.restype = pointer
header = lib.inspect_header
header.argtypes = (pointer, c.c_int)
saved = lib.inspect_saved
saved.argtypes = (pointer, c.py_object)
saved.restype = c.py_object
init = lib.client_init
repeat = lib.client_repeat
index = lib.client_index
init.argtypes = repeat.argtypes = index.argtypes = (pointer,)
init.restype = repeat.restype = pointer
index.restype = c.c_ssize_t

a, b = record(0), record(1)
assert a and b and a != b
assert header(a, 0) and header(b, 0)
exc = RuntimeError("preserved")
assert saved(a, exc) is exc
assert header(a, 1) and header(b, 0)
first = index(a)
assert first > 0 and init(a) == repeat(a) == a
second = index(b)
assert second == first + 1
assert saved(b, exc) is exc and init(b) == repeat(b) == b
assert (index(a), index(b)) == (first, second)
assert header(a, 1) and header(b, 1)
