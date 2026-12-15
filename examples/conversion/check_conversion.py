"""Conversion precedence, radix validation, and conditional overflow."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for fn in (lib.client_long, lib.client_float, lib.client_index):
    fn.argtypes = [ctypes.py_object]
    fn.restype = ctypes.py_object
lib.client_to_base.argtypes = [ctypes.py_object, ctypes.c_int]
lib.client_to_base.restype = ctypes.py_object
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
