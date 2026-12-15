"""Exercise synthetic interrupts without sending any OS signal."""

import ctypes as c
import signal
import sys


lib = c.PyDLL(sys.argv[1])


def bind(name, result=c.c_int, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f


interrupt = bind("client_interrupt", None)
request = bind("client_request", c.c_int, c.c_int)
occurred = bind("client_occurred")
check = bind("client_check")
consume = bind("client_consume")
deliver = bind("client_deliver")
queue = bind("inspect_queue", c.c_int, c.c_int, c.c_int)
reject = bind("inspect_rejected")

assert check() == 0 and occurred() == 0
for invalid in (-1, 0, signal.NSIG, 2**31 - 1):
    assert request(invalid) == -1
assert reject() == 1


class Error(Exception):
    pass


seen = []


def observe(signum, frame):
    seen.append(signum)


def fail(signum, frame):
    assert signum == signal.SIGINT
    raise Error()


old = {n: signal.getsignal(n) for n in (signal.SIGINT, signal.SIGUSR1, signal.SIGUSR2)}
try:
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    interrupt()
    assert request(signal.SIGINT) == 0
    assert consume() == occurred() == deliver() == 0

    signal.signal(signal.SIGINT, observe)
    assert consume() == 1
    assert occurred() == 0
    assert check() == 0
    assert seen == []
    assert deliver() == 0
    assert seen == [signal.SIGINT]

    seen.clear()
    first, second = sorted((signal.SIGUSR1, signal.SIGUSR2))
    signal.signal(first, observe)
    signal.signal(second, observe)
    assert queue(first, second) == 0
    assert seen == [first, second]

    signal.signal(signal.SIGINT, fail)
    try:
        deliver()
    except Error:
        pass
    else:
        raise AssertionError("signal callback exception was lost")
    assert check() == 0 and occurred() == 0
finally:
    for signum, handler in old.items():
        signal.signal(signum, handler)
