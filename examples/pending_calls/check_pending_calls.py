"""Exercise the bounded queue with an attached main thread and a worker."""

from concurrent.futures import ThreadPoolExecutor
from ctypes import PyDLL, c_int
from sys import argv


lib = PyDLL(argv[1])


def check(name):
    inspect = getattr(lib, f"inspect_{name}")
    inspect.argtypes = ()
    inspect.restype = c_int
    assert inspect() == 1, name


for test in ("full", "release", "nested", "error"):
    check(test)
with ThreadPoolExecutor(max_workers=1) as pool:
    pool.submit(check, "other").result(timeout=5)
check("main")
