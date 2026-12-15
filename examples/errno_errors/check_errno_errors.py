"""Exercise POSIX errno capture, filename handling and pending signals."""

import ctypes as c
import errno
import os
import signal
import sys


lib = c.PyDLL(sys.argv[1], use_errno=True)
ptr = c.c_void_p


def bind(name, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = c.py_object
    return f


plain = bind("client_plain", c.py_object)
filename = bind("client_filename", c.py_object, c.c_char_p)
path = bind("client_path", c.py_object, ptr)
pair = bind("client_pair", c.py_object, ptr, ptr)
conversion_error = bind("client_conversion_error", c.c_char_p, c.py_object)
interrupted = bind("inspect_interrupted", c.py_object)


def raised(number, kind, f, *args):
    c.set_errno(number)
    try:
        f(*args)
    except kind as exc:
        assert type(exc) is kind
        return exc
    raise AssertionError(f"expected {kind.__name__}")


exc = raised(0, OSError, plain, OSError)
assert exc.args == (0, "Error") and exc.errno == 0
exc = raised(errno.ENOENT, FileNotFoundError, plain, OSError)
assert exc.args == (errno.ENOENT, os.strerror(errno.ENOENT))
assert exc.filename is None and exc.filename2 is None
exc = raised(errno.EINTR, InterruptedError, plain, OSError)
assert exc.errno == errno.EINTR
exc = raised(errno.EACCES, PermissionError, filename, OSError, None)
assert exc.errno == errno.EACCES and exc.filename is None

data = b"bad_\xff_path"
exc = raised(errno.ENOENT, FileNotFoundError, filename, OSError, data)
assert exc.errno == errno.ENOENT and exc.filename == os.fsdecode(data)

first, second = b"from", "to"
exc = raised(errno.EEXIST, FileExistsError, pair, OSError, id(first), id(second))
assert exc.filename is first and exc.filename2 is second and len(exc.args) == 2
exc = raised(errno.EEXIST, FileExistsError, pair, OSError, id(None), id(second))
assert exc.filename is None and exc.filename2 is None and len(exc.args) == 5
written = 17
exc = raised(errno.EAGAIN, BlockingIOError, path, OSError, id(written))
assert exc.characters_written == written and exc.filename is None


class Custom(Exception):
    pass


class Substitute(Exception):
    def __new__(cls, *args):
        return RuntimeError("different class")


class Failure(Exception):
    def __init__(self, *args):
        raise ValueError("constructor failed")


exc = raised(errno.EPERM, Custom, pair, Custom, id(first), id(second))
assert exc.args == (errno.EPERM, os.strerror(errno.EPERM), first, 0, second)
exc = raised(errno.EPERM, Custom, path, Custom, id(first))
assert exc.args == (errno.EPERM, os.strerror(errno.EPERM), first)
raised(errno.EPERM, RuntimeError, plain, Substitute)
raised(errno.EPERM, ValueError, plain, Failure)

for old in (0, errno.ENOENT):
    for sign in (b"", b"-"):
        c.set_errno(old)
        exc = conversion_error(sign + b"9" * 100, OSError)
        assert type(exc) is OSError and exc.errno == errno.ERANGE
    c.set_errno(old)
    assert conversion_error(b"42", OSError).errno == old


class Pending(Exception):
    pass


def handler(signum, frame):
    assert signum == signal.SIGINT
    raise Pending()


previous = signal.signal(signal.SIGINT, handler)
try:
    raised(0, Pending, interrupted, OSError)
finally:
    signal.signal(signal.SIGINT, previous)
