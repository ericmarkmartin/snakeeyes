"""Check disposition changes and complete restoration in this test process."""

from ctypes import CDLL, c_int
from signal import SIGUSR1, getsignal
from sys import argv


lib = CDLL(argv[1])
inspect = lib.inspect_signals
inspect.argtypes = ()
inspect.restype = c_int
original = getsignal(SIGUSR1)
assert inspect() == 1
assert getsignal(SIGUSR1) is original
