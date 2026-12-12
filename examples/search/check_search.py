"""Exercise dispatch and the observable extent of each search."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
membership = (lib.client_contains, lib.client_in)
for client in (*membership, lib.client_count, lib.client_index):
    client.argtypes = [ctypes.py_object, ctypes.py_object]
    client.restype = ctypes.c_int if client in membership else ctypes.c_ssize_t


class Custom:
    def __contains__(self, value):
        return False

    def __iter__(self):
        yield from (0, 1, 1)

    def count(self, value):
        raise AssertionError("called the Python count method")

    def index(self, value):
        raise AssertionError("called the Python index method")


for client in membership:
    assert client(Custom(), 1) == 0
    assert client(iter([]), 1) == 0

assert lib.client_index(Custom(), 1) == 1
assert lib.client_count(Custom(), 1) == 2
assert lib.client_count([], 1) == 0
try:
    lib.client_index([], 1)
except ValueError:
    pass
else:
    raise AssertionError("absent index succeeded")


class Identity:
    def __eq__(self, other):
        raise AssertionError("identity should short-circuit equality")


item = Identity()
for client in (*membership, lib.client_index):
    it = iter([item, 7])
    assert client(it, item) == (1 if client in membership else 0)
    assert next(it) == 7
assert lib.client_count([item, item], item) == 2

failure = LookupError("comparison failed")


class Fails:
    def __eq__(self, other):
        assert lib.client_count((1, 1), 1) == 2
        raise failure


for client in (*membership, lib.client_count, lib.client_index):
    try:
        client(iter([Fails()]), 0)
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("lost equality error")

# Both C argument values can point at the same object.
recursive = []
recursive.append(recursive)
assert lib.client_index(recursive, recursive) == 0
recursive.clear()
