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
