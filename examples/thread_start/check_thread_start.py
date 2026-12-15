"""Run callbacks and the special non-returning exit path on native workers."""

from ctypes import CDLL, c_int
from sys import argv


lib = CDLL(argv[1])

for name in ("launch", "transfer", "exit"):
    check = getattr(lib, f"inspect_{name}")
    check.argtypes = ()
    check.restype = c_int
    assert check() == 1, name
