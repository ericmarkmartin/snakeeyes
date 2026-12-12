"""Numeric handlers can return the receiver, a different object, or an error."""
import ctypes
import operator
import sys

lib = ctypes.PyDLL(sys.argv[1])
failure = ValueError("handler failed")


def fail(self):
    raise failure


def expect_error(fn, obj, expected):
    try:
        fn(obj)
    except expected as error:
        if expected is ValueError:
            assert error is failure
    else:
        raise AssertionError("expected a numeric error")


for name, method, oracle in (
    ("positive", "__pos__", operator.pos),
    ("negative", "__neg__", operator.neg),
    ("invert", "__invert__", operator.invert),
    ("absolute", "__abs__", abs),
):
    client = getattr(lib, "client_" + name)
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.py_object
    for n in (0, 5, -1, -(2**90)):
        assert client(n) == oracle(n)
    obj = type("Alias", (), {method: lambda self: self})()
    count = sys.getrefcount(obj)
    returned = client(obj)
    assert returned is obj and sys.getrefcount(obj) == count + 1
    del returned
    assert sys.getrefcount(obj) == count
    assert client(type("Arbitrary", (), {method: lambda self: None})()) is None
    expect_error(client, type("Fails", (), {method: fail})(), ValueError)
    expect_error(client, object(), TypeError)

for client in (lib.client_hash, lib.client_unhashable):
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.c_ssize_t

for n in (-1, 0, -5, 2**100):
    obj = type("Hashed", (), {"__hash__": lambda self: n})()
    assert lib.client_hash(obj) == hash(n)
expect_error(lib.client_hash, [], TypeError)
expect_error(lib.client_hash, type("Fails", (), {"__hash__": fail})(), ValueError)
expect_error(lib.client_unhashable, 42, TypeError)
