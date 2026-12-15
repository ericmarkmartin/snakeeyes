"""Check callback order after normal interpreter shutdown in fresh processes."""

import subprocess
import sys
from ctypes import PyDLL, c_int, c_void_p


def child(free, repeat):
    lib = PyDLL(sys.argv[1])
    register = lib.client_register
    register.argtypes = (c_void_p,)
    register.restype = c_int
    pair = lib.client_pair
    pair.argtypes = (c_void_p, c_void_p)
    pair.restype = c_int
    for _ in range(32 - free):
        assert register(lib.client_noop) == 0
    assert pair(lib.mark_first, lib.mark_first if repeat else lib.mark_second) == free
    assert register(lib.mark_second) == -1


if len(sys.argv) == 2:
    for free, repeat, expected in [(0, 0, b""), (1, 0, b"a"), (2, 0, b"ba"), (2, 1, b"aa")]:
        result = subprocess.run(
            [sys.executable, "-S", __file__, sys.argv[1], str(free), str(repeat)],
            stdout=subprocess.PIPE, check=True, timeout=5,
        )
        assert result.stdout == expected, (expected, result.stdout)
else:
    child(int(sys.argv[2]), int(sys.argv[3]))
