"""Exercise a borrowed y conversion in the state produced by p."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, integer, size = c.c_void_p, c.c_int, c.c_ssize_t
parse = lib.client_predicate_bytes
counted = lib.client_predicate_counted
run = lib.client_truth_and_bytes
parse.argtypes = [c.py_object, c.c_char_p, c.POINTER(integer), c.POINTER(ptr)]
counted.argtypes = [*parse.argtypes, c.POINTER(size)]
run.argtypes = [c.py_object, c.c_char_p, c.POINTER(ptr)]


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


# Export three bytes from four bytes of backing storage. The last byte
# stays zero even when there are no zeros in the logical payload.
backing = c.create_string_buffer(b"abc")
source = (c.c_char * 3).from_buffer(backing)
events = []


class Change:
    def __init__(self, fill, result):
        self.fill = fill
        self.result = result

    def __bool__(self):
        events.append(self.fill)
        source[1] = self.fill
        if self.result is None:
            raise LookupError
        return self.result


for result in (True, False):
    for fill in (b"\0", b"X"):
        for local in (False, True):
            source[1] = b"X" if fill == b"\0" else b"\0"
            events.clear()
            p, flag = ptr(17), integer(23)
            args = (Change(fill, result), source)
            call = (run, args, b"py", p) if local else (parse, args, b"py", flag, p)
            if fill == b"\0":
                fail(ValueError, *call)
            else:
                fn, *values = call
                assert fn(*values) == (int(result) if local else 1)
            assert events == [fill] and p.value == c.addressof(backing)
            assert flag.value == (23 if local else int(result))
            assert backing.raw == b"a" + fill + b"c\0"

        events.clear()
        p, n, flag = ptr(17), size(41), integer(23)
        assert counted(args, b"py#", flag, p, n) == 1
        assert n.value == 3 and p.value == c.addressof(backing)
        assert flag.value == int(result) and events == [fill]

# When p fails, the y conversion never clears its pointer. When p
# succeeds but y rejects a release slot, the pointer has been cleared.
p, flag = ptr(17), integer(23)
bad = bytearray(b"xyz")
fail(LookupError, parse, (Change(b"Q", None), bad), b"py", flag, p)
assert flag.value == 23 and p.value == 17 and backing.raw == b"aQc\0"
fail(TypeError, parse, (True, bad), b"py", flag, p)
assert flag.value == 1 and p.value is None
p.value = 17
assert parse((False,), b"p|y", flag, p) == 1
assert flag.value == 0 and p.value == 17

# y# needs only the stated extent.
raw = (c.c_char * 3)(b"a", b"b", b"c")
assert counted((True, raw), b"py#", flag, p, n) == 1
assert n.value == 3 and p.value == c.addressof(raw) and flag.value == 1
