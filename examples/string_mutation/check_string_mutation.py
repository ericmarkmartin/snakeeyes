"""Exercise reference transfer, checked writes, resizing and interning."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, size = c.py_object, c.c_void_p, c.c_ssize_t
slot = c.POINTER(ptr)


def bind(name, *args, result=None):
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


inc, dec = c.pythonapi.Py_IncRef, c.pythonapi.Py_DecRef
inc.argtypes = dec.argtypes = [ptr]
inc.restype = dec.restype = None


def owned(x):
    inc(id(x))
    return ptr(id(x))


def take(p):
    assert p.value
    value = c.cast(p, obj).value
    dec(p.value)
    p.value = None
    return value


append = bind("client_append", slot, ptr)
append_del = bind("client_append_del", slot, ptr)
append_copy = bind("client_append_copy", slot, ptr)
concat = bind("client_concat", slot, ptr)
concat_del = bind("client_concat_del", slot, ptr)
intern = bind("client_intern", slot)
resize = bind("client_resize", slot, size, result=c.c_int)
write = bind("client_write", obj, size, c.c_uint32, result=c.c_int)
array_concat = bind("client_array_concat", obj, obj, result=obj)
array_history = bind("client_array_history", obj, obj, result=obj)
array_rewrite = bind("test_array_rewrite", obj, c.c_int, result=obj)
array_resize = bind("client_array_resize", obj, size, result=c.c_int)
grow = bind("test_grow", c.c_uint32, result=obj)
unique_concat = bind("test_unique_concat", obj, result=obj)
unique_concat_del = bind("test_unique_concat_del", obj, result=obj)
pending = bind("test_pending", slot, c.c_int)


class Piece(str):
    pass


rhs = Piece("b\0🐍")
for fn in (append, append_del, append_copy):
    count = sys.getrefcount(rhs)
    for left in ("A", "", rhs):
        p = owned(left)
        fn(c.byref(p), owned(rhs) if fn is append_del else id(rhs))
        joined = take(p)
        assert joined == left + rhs
        if left == "":
            assert joined is rhs
        del joined
    del left
    assert sys.getrefcount(rhs) == count
    p = owned(rhs)
    empty = ""
    fn(c.byref(p), owned(empty) if fn is append_del else id(empty))
    assert take(p) is rhs

    p = owned(empty)
    fn(c.byref(p), owned(empty) if fn is append_del else id(empty))
    assert take(p) is empty
    empty_subclass = Piece("")
    p = owned(empty_subclass)
    fn(c.byref(p), owned(empty) if fn is append_del else id(empty))
    assert take(p) is empty_subclass
    p = owned(empty_subclass)
    fn(c.byref(p), owned(rhs) if fn is append_del else id(rhs))
    joined = take(p)
    assert type(joined) is str and joined == rhs and joined is not rhs
    del joined

    bad = object()
    initial = sys.getrefcount(bad)
    p = owned(rhs)
    fails(SystemError, fn, c.byref(p), owned(bad) if fn is append_del else id(bad))
    assert p.value is None
    assert sys.getrefcount(bad) == initial
    assert sys.getrefcount(rhs) == count

# Keep a Python reference to force the shared-left path. Include
# distinct storage widths and the case where both operands alias.
samples = [s.encode().decode() for s in ("A\0z", "ÿé", "π漢", "🐍🚀")]
for fn in (append, append_del, append_copy):
    for left in samples:
        for right in samples:
            before = (sys.getrefcount(left), sys.getrefcount(right))
            p = owned(left)
            fn(c.byref(p), owned(right) if fn is append_del else id(right))
            joined = take(p)
            assert joined == left + right and joined is not left and joined is not right
            assert before == (sys.getrefcount(left), sys.getrefcount(right))
            del joined
    del left, right

for fn in (append, append_del):
    p = ptr()
    fails(SystemError, fn, c.byref(p), None)
    p = owned(rhs)
    fails(SystemError, fn, c.byref(p), None)
    assert p.value is None

# CPython checks the address of the left slot separately from its
# contents. The consuming variant releases the right reference even
# if there is no writable left slot. Both paths preserve an older error.
for fn in (append, append_del):
    count = sys.getrefcount(rhs)
    fails(SystemError, fn, None, owned(rhs) if fn is append_del else id(rhs))
    p = ptr()
    fails(SystemError, fn, c.byref(p), owned(rhs) if fn is append_del else id(rhs))
    assert p.value is None and sys.getrefcount(rhs) == count
fails(ValueError, pending, None, 1)


class WatchedText(str):
    def __del__(self):
        observed.append(p.value)


for fn in (append, append_del):
    observed = []
    p = owned(WatchedText("old"))
    fails(SystemError, fn, c.byref(p), None)
    assert p.value is None and observed == [None]

# The copying success path in this CPython version decrements the old
# left reference before storing the result. Inspect only the address
# bits during the finalizer, without following the stale pointer.
for fn in (append, append_del, append_copy):
    observed = []
    p = owned(WatchedText("old"))
    old_address = p.value
    fn(c.byref(p), owned(rhs) if fn is append_del else id(rhs))
    assert observed == [old_address]
    assert take(p) == "old" + rhs

observed = []
p = owned(WatchedText("pending"))
fails(ValueError, pending, c.byref(p), 1)
assert p.value is None and observed == [None]

for code, initial in enumerate((b"left", "left")):
    p = owned(initial)
    fails(ValueError, pending, c.byref(p), code)
    assert p.value is None

buf = bytearray(b"\0xy")
for fn in (concat, concat_del):
    count = sys.getrefcount(buf)
    p = ptr()
    fn(c.byref(p), owned(buf) if fn is concat_del else id(buf))
    assert p.value is None
    p = owned(b"a")
    fn(c.byref(p), None)
    assert p.value is None
    p = owned(b"a")
    fn(c.byref(p), owned(buf) if fn is concat_del else id(buf))
    assert take(p) == b"a\0xy"
    assert sys.getrefcount(buf) == count
    p = owned(buf)
    bad = object()
    fails(TypeError, fn, c.byref(p), owned(bad) if fn is concat_del else id(bad))
    assert p.value is None
    assert sys.getrefcount(buf) == count

# During Py_CLEAR and Py_SETREF a finalizer sees the published slot.
class WatchedBytes(bytes):
    def __del__(self):
        observed.append(p.value)


for fn in (concat, concat_del):
    p = ptr()
    fn(c.byref(p), None)
    assert p.value is None

    observed = []
    p = owned(WatchedBytes(b"old"))
    fn(c.byref(p), None)
    assert p.value is None and observed == [None]

    observed.clear()
    p = owned(WatchedBytes(b"old"))
    fn(c.byref(p), owned(buf) if fn is concat_del else id(buf))
    assert observed == [p.value]
    assert take(p) == b"old\0xy"

    observed.clear()
    bad = object()
    p = owned(WatchedBytes(b"old"))
    fails(TypeError, fn, c.byref(p), owned(bad) if fn is concat_del else id(bad))
    assert p.value is None and observed == [None]

    # Two exports may share all their source bytes. A nonempty result
    # must be fresh, with one outstanding input reference per caller.
    for raw in (b"x", b"ab", b"A\0B", b"abc\0", bytes(range(256))):
        original = bytes(bytearray(raw))
        before = sys.getrefcount(original)
        p = owned(original)
        fn(c.byref(p), owned(original) if fn is concat_del else id(original))
        assert p.value != id(original)
        assert take(p) == raw + raw
        assert sys.getrefcount(original) == before
        assert original == raw

    original = bytes(range(10))
    before = sys.getrefcount(original)
    empty = b""
    p = owned(empty)
    fn(c.byref(p), owned(original) if fn is concat_del else id(original))
    assert take(p) is original
    p = owned(original)
    fn(c.byref(p), owned(empty) if fn is concat_del else id(empty))
    assert take(p) is original
    assert sys.getrefcount(original) == before

    # Two empty non-exact operands go through the static bytes singleton.
    left = bytearray()
    right = memoryview(b"")
    p = owned(left)
    fn(c.byref(p), owned(right) if fn is concat_del else id(right))
    assert take(p) is empty
    left.extend(b"released")
    right.release()


# A fresh exact left operand takes the in-place branch. An empty
# export still passes through _PyBytes_Resize and the zero-byte copy.
for rhs_bytes in (b"", b"\0", b"right\0tail", bytes(range(256)) * 128):
    before = sys.getrefcount(rhs_bytes)
    assert unique_concat(rhs_bytes) == b"ab" + rhs_bytes
    assert sys.getrefcount(rhs_bytes) == before
    assert unique_concat_del(rhs_bytes) == b"fresh\0lhs" + rhs_bytes
    assert sys.getrefcount(rhs_bytes) == before

assert unique_concat(buf) == b"ab\0xy"
bad = object()
before = sys.getrefcount(bad)
for fn in (unique_concat, unique_concat_del):
    fails(TypeError, fn, bad)
    assert sys.getrefcount(bad) == before
assert array_concat(memoryview(b"b"), buf) == bytearray(b"b\0xy")
fails(TypeError, array_concat, buf, object())
fails(TypeError, array_concat, memoryview(b"abcd")[::2], buf)
buf.append(0)  # no stale buffer exports, even on failure


# The two descriptors for a self-concatenation are distinct. Releasing
# both must restore the input count and allow its next resize.
for raw in (b"", b"\0", b"left\0right"):
    original = bytearray(raw)
    empty = bytearray()
    before = sys.getrefcount(original), sys.getrefcount(empty)
    doubled = array_concat(original, original)
    assert type(doubled) is bytearray and doubled == raw + raw
    assert doubled is not original
    assert array_concat(empty, original) == raw
    assert array_concat(original, empty) == raw
    assert (sys.getrefcount(original), sys.getrefcount(empty)) == before
    original.append(33)
    empty.append(42)
    assert doubled == raw + raw


for raw in (b"b", b"w\0xy", b"\xff\0"):
    changed = bytearray(raw)
    assert array_rewrite(changed, -1) is changed
    assert changed == b"A" + raw[1:]
    for mode in range(4):
        changed = bytearray(raw)
        before = sys.getrefcount(changed)
        doubled = array_rewrite(changed, mode)
        assert changed == (b"A" + raw[1:] if mode else raw)
        assert doubled == changed + changed
        assert doubled is not changed and type(doubled) is bytearray
        assert sys.getrefcount(changed) == before
        changed.append(0)

    original = bytearray(raw)
    before = sys.getrefcount(original)
    saved = array_rewrite(original, -2)
    assert original == b"A" + raw[1:]
    assert saved == raw + raw and saved is not original
    assert sys.getrefcount(original) == before
    original.append(0)
    saved.append(0)
    assert saved == raw + raw + b"\0"

for invalid in (b"bytes", bytearray()):
    fails(ValueError, array_rewrite, invalid, 0)


class Rejecting:
    def __init__(self, left):
        self.left = left
        self.calls = 0

    def __buffer__(self, flags):
        self.calls += 1
        self.left[0] = 65
        raise ValueError("rejected")


left = bytearray(b"ab")
rejected = Rejecting(left)
fails(TypeError, array_concat, object(), rejected)
assert rejected.calls == 0 and left == b"ab"
before = sys.getrefcount(left)
fails(TypeError, array_concat, left, rejected)
assert rejected.calls == 1 and left == b"Ab"
assert sys.getrefcount(left) == before
left.append(33)

left = bytearray(b"cd")
rejected = Rejecting(left)
fails(TypeError, array_history, object(), rejected)
assert rejected.calls == 0 and left == b"cd"
before = sys.getrefcount(left)
fails(TypeError, array_history, left, rejected)
assert rejected.calls == 1 and left == b"Ad"
assert sys.getrefcount(left) == before
left.append(0)


class ChangesLeft:
    def __buffer__(self, flags):
        buf[0] = 65
        return memoryview(b"def")


assert array_concat(buf, ChangesLeft()) == b"Axy\0def"
with memoryview(buf):
    assert array_resize(buf, len(buf)) == 0
    fails(BufferError, array_resize, buf, 1)
assert array_resize(buf, 2) == 0 and buf == b"Ax"
assert array_resize(buf, 20) == 0 and len(buf) == 20
assert array_resize(buf, 2) == 0 and buf == b"Ax"

canonical = sys.intern("".join(["snakeeyes", " shared", " text"]))
duplicate = canonical.encode().decode()
assert duplicate is not canonical
p = owned(duplicate)
intern(c.byref(p))
assert take(p) is canonical
p = owned(rhs)
intern(c.byref(p))
assert take(p) is rhs

fails(SystemError, resize, None, 0)
p = ptr()
fails(SystemError, resize, c.byref(p), 0)
assert p.value is None
other = object()
p = owned(other)
fails(SystemError, resize, c.byref(p), 0)
assert take(p) is other

# The unchanged-length test precedes the length-zero shortcut.
empty_subclass = Piece("")
p = owned(empty_subclass)
assert resize(c.byref(p), 0) == 0 and take(p) is empty_subclass
for value in samples:
    p = owned(value)
    assert resize(c.byref(p), len(value) - 1) == 0
    assert take(p) == value[:-1]
    p = owned(value)
    # The header and terminator already exceed the signed limit.
    fails(MemoryError, resize, c.byref(p), sys.maxsize)
    assert take(p) is value

# The slot owns the only reference to this newly decoded, unhashed
# string. Passing its address directly keeps the write guard meaningful.
write_private = lib["client_write"]
write_private.argtypes = [ptr, size, c.c_uint32]
write_private.restype = c.c_int
for value in samples:
    p = owned(value.encode().decode())
    n = len(value)
    assert resize(c.byref(p), n + 2) == 0
    # Finish the extension before observing or publishing the text.
    assert write_private(p, n, 0) == 0
    assert write_private(p, n + 1, ord(value[0])) == 0
    assert take(p) == value + "\0" + value[0]

    p = owned(value.encode().decode())
    assert resize(c.byref(p), n - 1) == 0
    saved = p.value
    fails(MemoryError, resize, c.byref(p), sys.maxsize)
    assert p.value == saved
    assert write_private(p, 0, ord(value[0])) == 0
    assert take(p) == value[:-1]


# Populate UTF-8 metadata without adding a Python reference to the
# private string. Never read an old view after changing the length.
as_utf8 = c.pythonapi.PyUnicode_AsUTF8AndSize
as_utf8.argtypes = [ptr, c.POINTER(size)]
as_utf8.restype = ptr


def check_view(p, value):
    length = size()
    address = as_utf8(p, c.byref(length))
    encoded = value.encode()
    assert address and length.value == len(encoded)
    assert c.string_at(address, length.value + 1) == encoded + b"\0"
    return address


for value in samples:
    seed = value + "\0"
    n = len(seed)
    p = owned(seed.encode().decode())
    first = check_view(p, seed)
    # The first overflow guard leaves even a separate cache intact.
    fails(MemoryError, resize, c.byref(p), sys.maxsize)
    assert check_view(p, seed) == first
    assert resize(c.byref(p), n + 1) == 0
    assert write_private(p, n, ord(value[0])) == 0
    check_view(p, seed + value[0])
    assert resize(c.byref(p), n - 1) == 0
    check_view(p, value)
    assert take(p) == value

    # Zero-length replacement drops the old string and its cache.
    p = owned(seed.encode().decode())
    check_view(p, seed)
    assert resize(c.byref(p), 0) == 0
    assert take(p) == ""

# Keep a distinct, exact right operand. A successful write confirms
# the private left passed the count, hash, interning and type guards.
for fn in (append, append_del, append_copy):
    for left in samples:
        for right in samples:
            count = sys.getrefcount(right)
            p = owned(left.encode().decode())
            assert write_private(p, 0, ord(left[0])) == 0
            fn(c.byref(p), owned(right) if fn is append_del else id(right))
            assert take(p) == left + right
            assert sys.getrefcount(right) == count
        del right
        # The rejected call clears and drops a compact last owner.
        p = owned(left.encode().decode())
        bad = object()
        count = sys.getrefcount(bad)
        fails(SystemError, fn, c.byref(p), owned(bad) if fn is append_del else id(bad))
        assert p.value is None and sys.getrefcount(bad) == count
    del left

# Py_SETREF publishes the replacement before the old value is dropped.
for length in (0, 3):
    observed = []
    p = owned(WatchedText("resize"))
    assert resize(c.byref(p), length) == 0
    assert observed == [p.value]
    assert take(p) == "resize"[:length]

# A sole subtype reference still takes the copy path. An oversized
# request preserves the receiver and any cached view. On a later
# success the finalizer sees the replacement, including for growth.
for value in samples:
    seed = value + "\0"
    for warmed in (False, True):
        for delta in (-1, 1):
            observed = []
            p = owned(WatchedText(seed))
            original = p.value
            if warmed:
                view = check_view(p, seed)
            fails(MemoryError, resize, c.byref(p), sys.maxsize)
            assert p.value == original and not observed
            if warmed:
                assert check_view(p, seed) == view
            assert resize(c.byref(p), len(seed) + delta) == 0
            assert p.value != original and observed == [p.value]
            if delta == 1:
                assert write_private(p, len(seed), ord(value[0])) == 0
            result = take(p)
            assert type(result) is str
            assert result == (value if delta == -1 else seed + value[0])

p = owned(canonical)
fails(SystemError, resize, c.byref(p), -1)
assert p.value == id(canonical)
assert resize(c.byref(p), len(canonical)) == 0 and p.value == id(canonical)
assert resize(c.byref(p), 6) == 0 and take(p) == "snakee"
p = owned(canonical)
assert resize(c.byref(p), 0) == 0 and take(p) == ""
fails(IndexError, write, canonical, -1, 65)
fails(IndexError, write, canonical, len(canonical), 65)
fails(SystemError, write, canonical, 0, 65)
fails(TypeError, write, rhs, 0, 65)
assert grow(ord("c")) == "abc"
assert grow(0) == "ab\0"
fails(ValueError, grow, 128)
fails(ValueError, grow, 0x110000)

# Obtain the only reference in C so the write guard can succeed.
fill = bind("test_fill", c.c_char_p, size, size, c.c_uint32,
            c.POINTER(c.c_uint32), result=obj)
selected = c.c_uint32()
for seed, ch in (("xy", 0), ("abcd", 127), ("ÿa", 128), ("üç", 255),
                 ("πab", 256), ("漢字", 65535), ("🌞☔", 65536),
                 ("🐍⚗️", 0x10ffff)):
    for i in range(len(seed)):
        s = fill(seed.encode(), len(seed), i, ch, c.byref(selected))
        assert selected.value == ch and s == chr(ch) * len(seed)
assert fill(b"abcd", 2, 2, 65, c.byref(selected)) == "AAcd"
assert selected.value == ord("c")
for count, i in ((0, -1), (2, -1), (2, 2), (3, 0)):
    fails(IndexError, fill, b"ab", count, i, 65, c.byref(selected))
    assert selected.value == 0xffffffff
for seed, ch in (("ab", 128), ("üa", 256), ("漢字", 65536), ("🐍🐍", 0x110000)):
    fails(ValueError, fill, seed.encode(), 2, 0, ch, c.byref(selected))
    assert selected.value == 0xffffffff
