"""Test ABI function spellings, including identity without Python dispatch."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None
lib.client_is.argtypes = [ctypes.py_object, ctypes.py_object]
lib.client_is.restype = ctypes.c_int
lib.client_constant_true.argtypes = [ctypes.c_uint]
lib.client_constant_true.restype = ctypes.c_int
constants = (None, False, True, Ellipsis, NotImplemented, 0, 1, "", b"", ())


class Trap:
    def __eq__(self, other):
        raise AssertionError("identity called __eq__")

    def __bool__(self):
        raise AssertionError("identity called __bool__")


for name in ("constant", "constant_borrowed", "promote_constant"):
    get = getattr(lib, "client_" + name)
    get.argtypes = [ctypes.c_uint]
    get.restype = ctypes.c_void_p
    for index, obj in enumerate(constants):
        ptr = get(index)
        assert ptr == id(obj)
        if name != "constant_borrowed":
            decref(ptr)
    for bad in (len(constants), 2**32 - 1):
        try:
            get(bad)
        except SystemError:
            pass
        else:
            raise AssertionError("invalid constant ID succeeded")

for index, obj in enumerate(constants):
    assert lib.client_constant_true(index) == int(obj is True)

values = constants + (Trap(), Trap(), [], [], 1.0)
for x in values:
    for y in values:
        assert lib.client_is(x, y) == int(x is y)
    for name, expected in (("none", None), ("false", False), ("true", True)):
        test = getattr(lib, "client_is_" + name)
        test.argtypes = [ctypes.py_object]
        test.restype = ctypes.c_int
        assert test(x) == int(x is expected)
