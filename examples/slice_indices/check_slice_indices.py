"""Compare slice unpacking, adjustment and length against CPython."""
import ctypes as c
from itertools import product
import sys

lib = c.PyDLL(sys.argv[1])
obj, size = c.py_object, c.c_ssize_t
slot = c.POINTER(size)
high = sys.maxsize
low = -high - 1


def bind(name, *args, result=c.c_int):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls:
        return
    raise AssertionError((cls, fn, args))


unpack = bind("client_unpack", obj, slot, slot, slot)
adjust = bind("client_adjust", size, slot, slot, size, result=size)
get = bind("client_get", obj, size, slot, slot, slot)
get_ex = bind("client_get_ex", obj, size, slot, slot, slot, slot)
count = bind("client_count", obj, size, result=size)
overflow = bind("test_overflow", obj, size, slot, slot, slot)
sentinels = (900, 901, 902, 903)


def slots():
    return [size(i) for i in sentinels]


def actual(output):
    return tuple(x.value for x in output)


def endpoint(n, default):
    return default if n is None else min(max(n, low), high)


extremes = [None, low * 2, low, -high, -5, -1, 0, 1, 3, 7, high, high * 2]
for start, stop, step in product(extremes, repeat=3):
    if step == 0:
        continue
    s = slice(start, stop, step)
    d = max(-high, endpoint(step, 1))
    raw = endpoint(start, high if d < 0 else 0), endpoint(stop, low if d < 0 else high), d
    out = slots()
    assert unpack(s, *out[:3]) == 0 and actual(out)[:3] == raw
    for length in (0, 1, 5, high):
        expected = slice(start, stop, d).indices(length)
        expected_size = len(range(*expected))
        a, b = size(raw[0]), size(raw[1])
        assert adjust(length, a, b, d) == expected_size
        assert (a.value, b.value, d) == expected
        assert count(s, length) == expected_size
        assert get_ex(s, length, *out) == 0 and actual(out) == (*expected, expected_size)

events = []


class Index:
    def __init__(self, value):
        self.value = value

    def __index__(self):
        events.append(self.value)
        if self.value is None:
            raise OverflowError("callback")
        return self.value


s = slice(Index(-1), Index(7), Index(2))
out = slots()
assert count(s, 9) == 0 and events == [2, -1, 7]
events.clear()
assert get(s, 9, *out[:3]) == -1 and not events and actual(out) == sentinels

for s, cls, written, log in [
    (slice(1, 2, Index(None)), OverflowError, sentinels, [None]),
    (slice(1, 2, 0), ValueError, (900, 901, 0, 903), []),
    (slice(Index(None), 2, Index(-2)), OverflowError, (900, 901, -2, 903), [-2, None]),
    (slice(Index(4), Index(None), 2), OverflowError, (4, 901, 2, 903), [4, None]),
    (slice(-1, "bad", None), TypeError, (-1, 901, 1, 903), []),
]:
    for fn, args in [(unpack, (s,)), (get_ex, (s, 8)), (count, (s, 8))]:
        out = slots()
        events.clear()
        extra = [] if fn is count else out[:3] if fn is unpack else out
        fails(cls, fn, *args, *extra)
        assert events == log
        if fn is not count:
            assert actual(out) == written


def legacy(s, length, fn=get):
    out = slots()
    return fn(s, length, *out[:3]), actual(out)[:3]


assert legacy(slice(None, None, -1), 5) == (0, (4, -1, -1))
assert legacy(slice(None), 0) == (-1, (0, 0, 1))
assert legacy(slice(5, 5, 1), 5) == (-1, (5, 5, 1))
assert legacy(slice(-8, -9, 1), 5) == (0, (-3, -4, 1))
assert legacy(slice(1, None, 0), 5) == (-1, (1, 5, 0))
assert legacy(slice(1, object(), 3), 5) == (-1, (1, 901, 3))
assert legacy(slice(high + 1, None), 5, overflow) == (0, (4, 5, 1))
assert legacy(slice(None, None, low - 1), 5, overflow) == (0, (4, -1, -1))
assert legacy(slice(high + 1, None, 0), 5, overflow) == (-1, (4, 5, 0))
