"""Protocol checks inspect type slots without calling the methods."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])


def check(name, yes, no):
    client = getattr(lib, "client_" + name)
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.c_int
    for obj in yes:
        assert client(obj) == 1, (name, type(obj))
    for obj in no:
        assert client(obj) == 0, (name, type(obj))


def forbidden(*args):
    raise AssertionError("a slot was invoked during a check")


class Slots:
    __call__ = __getitem__ = __index__ = __next__ = __anext__ = __buffer__ = forbidden


class DictSubclass(dict):
    __getitem__ = forbidden


obj = Slots()
check("callable", [obj, len], [None, 1])
check("sequence", [obj, [], b""], [{}, DictSubclass(), set()])
check("mapping", [obj, [], {}, DictSubclass()], [set(), 1])
check("number", [obj, 1, 1j, 2.0], ["1", None])
check("index", [obj, True, 3], [1j, 2.0])
check("iterator", [obj, iter(())], [[], None])
check("async_iterator", [obj], [iter(()), []])
check("buffer", [obj, b"", memoryview(b"")], [[], ""])

del Slots.__next__
check("iterator", [], [obj])

check("index_number", [obj, True, 3], [1j, 2.0, []])
del Slots.__index__
check("index_number", [], [obj])
Slots.__index__ = forbidden
check("index_number", [obj], [])
