"""Exercise the Limited API semaphore operations without holding the GIL."""

from ctypes import CDLL, c_int, c_longlong, c_uint, c_void_p
from sys import argv
from threading import Thread


lib = CDLL(argv[1])


def bind(name, result, *args):
    call = getattr(lib, f"client_{name}")
    call.argtypes = args
    call.restype = result
    return call


allocate = bind("allocate", c_void_p)
free = bind("free", None, c_void_p)
acquire = bind("acquire", c_int, c_void_p, c_int)
release = bind("release", None, c_void_p)
timed = bind("timed", c_uint, c_void_p, c_longlong, c_int)
attempt = bind("attempt", c_int, c_void_p)
temporary = bind("temporary", c_int)

assert temporary() == 1
lock = allocate()
assert lock
assert attempt(lock) == 1
assert acquire(lock, 0) == 1
assert attempt(lock) == 0
assert timed(lock, 0, 1) == 0
assert timed(lock, 1000, 0) == 0

# A different worker can release this lock. Wait for it to finish before free.
worker = Thread(target=release, args=(lock,))
worker.start()
worker.join(timeout=5)
assert not worker.is_alive()
assert acquire(lock, 0) == 1
release(lock)
assert timed(lock, -1, 0) == 1
release(lock)
assert acquire(lock, 1) == 1
release(lock)
free(lock)
