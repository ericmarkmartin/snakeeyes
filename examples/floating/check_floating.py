import ctypes
import math
import sys

lib = ctypes.PyDLL(sys.argv[1])
for fn in (lib.client_float_value, lib.client_long_value, lib.client_real, lib.client_imag):
    fn.argtypes = [ctypes.py_object]
    fn.restype = ctypes.c_double
lib.client_float_error.argtypes = lib.inspect_minus_one.argtypes = [ctypes.py_object]
lib.client_float_error.restype = ctypes.c_void_p
lib.inspect_minus_one.restype = ctypes.c_int
lib.client_float_parse.argtypes = [ctypes.py_object]
lib.client_float_parse.restype = ctypes.py_object
for fn in (lib.client_float_info, lib.client_float_max, lib.client_long_min, lib.client_complex_limits):
    fn.argtypes = []
    fn.restype = ctypes.py_object


class Float(float):
    def __float__(self):
        raise AssertionError("unexpected __float__ dispatch")


class IndexOnly:
    def __index__(self):
        return 17


class Components:
    def __complex__(self):
        return 3 - 4j

    def __float__(self):
        raise AssertionError("expected __complex__ to take priority")


failure = RuntimeError("conversion failed")


class Broken:
    def __float__(self):
        raise failure


assert lib.client_float_value(Float(-1)) == -1.0
assert math.copysign(1, lib.client_float_value(-0.0)) == -1
assert lib.client_float_value(IndexOnly()) == 17.0
assert lib.client_long_value(-1) == -1.0
assert lib.client_float_error(-1.0) is None
assert lib.inspect_minus_one(-1.0) == 0
assert lib.inspect_minus_one(Broken()) == 1
for obj in (3 - 4j, Components()):
    assert lib.client_real(obj) == 3.0
    assert lib.client_imag(obj) == -4.0
assert lib.client_real(IndexOnly()) == 17.0
assert lib.client_imag(IndexOnly()) == 0.0
for fn in (lib.client_float_value, lib.client_float_error, lib.client_real, lib.client_imag):
    try:
        fn(Broken())
    except RuntimeError as error:
        assert error is failure
    else:
        raise AssertionError("expected callback failure")

for fn, arg, exception in (
    (lib.client_long_value, 1 << 5000, OverflowError),
    (lib.client_long_value, IndexOnly(), TypeError),
    (lib.client_float_parse, "invalid", ValueError),
):
    try:
        fn(arg)
    except exception:
        pass
    else:
        raise AssertionError(f"expected {exception.__name__}")

for text in ("1.25", b"1.25", memoryview(b"1.25")):
    assert lib.client_float_parse(text) == 1.25
assert lib.client_float_info() == sys.float_info
assert lib.client_float_max() == sys.float_info.max
assert lib.client_long_min() == 0
assert lib.client_complex_limits() == complex(sys.float_info.min, sys.float_info.max)
