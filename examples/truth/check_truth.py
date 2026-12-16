"""Check Limited API truth tests, including callback effects and error identity."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for client in (lib.client_truth, lib.client_not):
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.c_int


class LengthOnly:
    def __init__(self, n):
        self.n = n

    def __len__(self):
        return self.n


calls = []
failure = ValueError("callback failed")


class Both:
    def __bool__(self):
        calls.append("bool")
        return bool(lib.client_truth(LengthOnly(0)))

    def __len__(self):
        raise AssertionError("truth used length before bool")


class Raises:
    def __bool__(self):
        raise failure


for client, positive in ((lib.client_truth, 1), (lib.client_not, 0)):
    for obj, truth in [(None, False), (object(), True), (LengthOnly(0), False),
                       (LengthOnly(3), True), (Both(), False)]:
        assert client(obj) == (positive if truth else 1 - positive)
    try:
        client(Raises())
    except ValueError as exc:
        assert exc is failure
    else:
        raise AssertionError("client swallowed the exception")
    try:
        client(LengthOnly(-1))
    except ValueError:
        pass
    else:
        raise AssertionError("negative length succeeded")

assert calls == ["bool", "bool"]

# Each operation uses one effective method. A false answer keeps its
# mutation, and Not must propagate a raised exception unchanged.
class TruthList(list):
    def __bool__(self):
        self.append(self)
        return False

    def __len__(self):
        raise AssertionError("a length slot ran after __bool__")


class RefusedList(TruthList):
    def __bool__(self):
        raise failure


for client, positive in ((lib.client_truth, 1), (lib.client_not, 0)):
    for empty, full in (([], [0]), ((), (0,))):
        assert client(empty) == 1 - positive
        assert client(full) == positive

    subject = TruthList([5])
    roots = sys.getrefcount(subject)
    assert client(subject) == 1 - positive
    assert list.__len__(subject) == 2 and subject[1] is subject
    assert sys.getrefcount(subject) == roots + 1
    subject.clear()
    assert sys.getrefcount(subject) == roots

    refused = RefusedList([5])
    try:
        client(refused)
    except ValueError as exc:
        assert exc is failure and refused == [5]
    else:
        raise AssertionError("truth retried through a length slot")
