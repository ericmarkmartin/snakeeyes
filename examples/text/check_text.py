"""Exercise the C search APIs against independent Python-level operations."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, integer, size, char, buf = c.py_object, c.c_int, c.c_ssize_t, c.c_uint32, c.c_char_p


def bind(name, args, result):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


read = bind("read", [obj, size], char)
ordinal = bind("ordinal", [integer], obj)
ascii_identity = bind("ascii_identity", [c.c_ubyte], integer)
substring = bind("substring", [obj, size, size], obj)
concat = bind("concat", [obj, obj], obj)
convert = bind("from_object", [obj], obj)
compare = bind("compare", [obj, obj], integer)
contains = bind("contains", [obj, obj], integer)
identifier = bind("identifier", [obj], integer)
ascii_cmp = bind("compare_ascii", [obj, buf], integer)
equal = bind("equal_utf8", [obj, buf], integer)
sized = bind("equal_size", [obj, buf, size], integer)
find = bind("find", [obj, obj, size, size, integer], size)
find_char = bind("find_char", [obj, char, size, size, integer], size)
tail = bind("tailmatch", [obj, obj, size, size, integer], size)
count = bind("count", [obj, obj, size, size], size)

# The generated client releases both references on a cache hit.
for value in range(128):
    assert ascii_identity(value) == 1
for value in (128, 194, 237, 255):
    try:
        ascii_identity(value)
    except UnicodeDecodeError as error:
        assert error.object == bytes([value])
    else:
        raise AssertionError(value)

# CPython stores two separate, immortal 128-entry character arrays.
for value in range(256):
    assert ordinal(value) is chr(value)
for value in (256, 0xD7FF, 0xD800, 0xDFFF, 0xFFFF, 0x10000, 0x10FFFF):
    assert ordinal(value) == chr(value)
for value in (-(2**31), -1, 0x110000, 2**31 - 1):
    try:
        ordinal(value)
    except ValueError as error:
        assert str(error) == "chr() arg not in range(0x110000)"
    else:
        raise AssertionError(value)

for s in ["", "aaa", "🐍ab🐍", "a\0é", "λ_2", "\ud800", "class", "0abc"]:
    assert identifier(s) == s.isidentifier()
    for i, ch in enumerate(s):
        assert read(s, i) == ord(ch)
        assert ordinal(ord(ch)) == ch
    raw = s.encode("utf-8", "surrogatepass")
    assert sized(s, raw, len(raw)) == ("\ud800" not in s)
    assert equal(s, raw) == ("\0" not in s and "\ud800" not in s)
    assert not equal(s, b"\xff")
    for t in ["", "a", "aa", "🐍", "\0", "🐍ab", "λ", s]:
        assert contains(s, t) == (t in s)
        assert compare(s, t) == (s > t) - (s < t)
        assert concat(s, t) == s + t
        for a, b in [(-99, 100), (-3, -1), (0, len(s)), (0, 0), (3, 1), (9, 10),
                     (-sys.maxsize-1, sys.maxsize)]:
            assert count(s, t, a, b) == s.count(t, a, b)
            for d in (-1, 1):
                expected = (s.find if d > 0 else s.rfind)(t, a, b)
                assert find(s, t, a, b, d) == expected
                assert tail(s, t, a, b, d) == (s.endswith if d > 0 else s.startswith)(t, a, b)
                if len(t) == 1:
                    assert find_char(s, ord(t), a, b, d) == expected

assert ascii_cmp("abc", b"abc") == 0
assert ascii_cmp("a\0b", b"ab") == -1
assert ascii_cmp("a\0λ", b"ab") == 1
assert substring("a🐍b", 1, 2) == "🐍"
assert substring("xy", 3, 2) == ""


class Custom(str):
    def __str__(self):
        raise AssertionError("should use storage")


copy = convert(Custom("s"))
assert type(copy) is str and copy == "s"
for error, fn, args in [(IndexError, read, ("xy", -1)), (IndexError, substring, ("xy", 0, -1))]:
    try:
        fn(*args)
    except error:
        pass
    else:
        raise AssertionError(fn)


# The singleton shortcut still calls PyUnicode_FromObject. Exact
# strings are retained, and subtypes produce a plain storage copy.
for payload in ("", "short", "a\0é", "a\u03bb", "\ud800z", "a🐍", "".join(["many", " bytes"])):
    before = sys.getrefcount(payload)
    assert convert(payload) is payload
    assert concat("", payload) is payload
    assert concat(payload, "") is payload
    assert sys.getrefcount(payload) == before
    custom = Custom(payload)
    before = sys.getrefcount(custom)
    for result in (convert(custom), concat("", custom), concat(custom, "")):
        assert type(result) is str and result == payload
    assert sys.getrefcount(custom) == before

# Exercise non-singleton storage, including an empty subtype (which
# uses the ordinary path) and repeated reads of the same operand.
for payload in ("a\0b", "é\0ñ", "λ\ud800", "🐍\0🐍"):
    before = sys.getrefcount(payload)
    assert concat(payload, payload) == payload * 2
    for other in ("z", "ø", "π", "🐍", Custom("")):
        other_before = sys.getrefcount(other)
        left = concat(payload, other)
        right = concat(other, payload)
        assert type(left) is type(right) is str
        assert left == payload + other and right == other + payload
        del left, right
        assert sys.getrefcount(other) == other_before
    assert sys.getrefcount(payload) == before

# Repeated inputs around a group of four hit both unrolled and
# scalar loops in every widening direction and argument order.
for first, second in (("ÿ", "λ"), ("ß", "🐍"), ("\ud800", "🐍")):
    for n in (1, 2, 3, 4, 5, 7, 8, 9, 31, 32, 33):
        prefix = (first + "\0" + first * n)[:n]
        wider = second * (n + 2)
        for a, b in ((prefix, wider), (wider, prefix)):
            result = concat(a, b)
            assert len(result) == len(a) + len(b)
            assert tuple(map(ord, result)) == tuple(map(ord, a)) + tuple(map(ord, b))
            assert read(result, len(a) - 1) == ord(a[-1])
            assert read(result, len(a)) == ord(b[0])

for fn, args, message in (
    (concat, (object(), 42), "must be str, not object"),
    (concat, ("", object()), 'can only concatenate str (not "object") to str'),
    (convert, (object(),), "Can't convert 'object' object to str implicitly"),
):
    try:
        fn(*args)
    except TypeError as error:
        assert str(error) == message
    else:
        raise AssertionError((fn, args))


class Stored(Custom):
    def __len__(self):
        raise AssertionError("substring should read the stored length")

    def __getitem__(self, key):
        raise AssertionError("substring should read the stored characters")


# Compare all bounds on short examples, including narrowing slices
# of wider representations. A whole exact input is returned by identity.
for plain in ("", "a", "a\0bc", "aÿbcdef", "aÿπbc", "aÿπ🐍bc", "\ud800a\0b"):
    n = len(plain)
    bounds = [*range(n + 2), sys.maxsize]
    for source in (plain, Stored(plain)):
        before = sys.getrefcount(source)
        for low in bounds:
            for high in bounds:
                found = substring(source, low, high)
                assert type(found) is str and found == plain[low:high]
                if source is plain and low == 0 and high >= n:
                    assert found is source
                del found
        for low, high in ((-1, n), (0, -1), (sys.maxsize, -1),
                          (-sys.maxsize - 1, sys.maxsize), (1, -sys.maxsize - 1)):
            try:
                substring(source, low, high)
            except IndexError as exc:
                assert str(exc) == "string index out of range"
            else:
                raise AssertionError((low, high))
        assert sys.getrefcount(source) == before


# Latin-1 storage, including the trailing zero, occupies complete
# eight-byte words. Vary the start modulo eight, the first high byte
# and the number of words the scanner can consume.
for high in (0, 7, 8, 15, 16, 30):
    points = [0 if k % 5 == 1 else 65 + k % 26 for k in range(31)]
    points[high] = 255
    plain = "".join(map(chr, points))
    for source in (plain, Stored(plain)):
        before = sys.getrefcount(source)
        for low in range(16):
            for count in (2, 3, 4, 7, 8, 9, 15, 16, 17, 30):
                result = substring(source, low, low + count)
                assert type(result) is str
                assert list(map(ord, result)) == points[low:low + count]
                del result
        assert sys.getrefcount(source) == before

# The UCS2 and UCS4 paths can choose any narrower class. Include
# every unrolled-loop tail, a surrogate, and the maximum code point.
for outer in (0xFFFF, 0x10FFFF):
    for peak in (0x7F, 0x80, 0xFF, 0x100, 0xD800, 0xFFFF, 0x10000, 0x10FFFF):
        if peak > outer:
            continue
        for n in range(1, 17):
            for position in {0, n // 2, n - 1}:
                points = [k % 0x20 for k in range(n)]
                points[position] = peak
                source = "".join(map(chr, [outer, *points, outer]))
                result = substring(source, 1, 1 + n)
                assert type(result) is str and list(map(ord, result)) == points
                assert read(result, position) == peak


class Ends(Stored):
    def startswith(self, *args):
        raise AssertionError("tailmatch should read the stored prefix")

    def endswith(self, *args):
        raise AssertionError("tailmatch should read the stored suffix")


# Cover all pairs of storage widths, including matches inside a wider
# input and inner mismatches whose first and last characters agree.
markers = ("q", "ÿ", "π", "\ud800", "\U0010ffff")
for marker in markers:
    plain = marker + "a\0qa" + marker
    for source in (plain, Ends(plain)):
        for low, high in ((1, -1), (-5, 5), (1, 5), (4, 2), (7, 8), (0, 6),
                          (-sys.maxsize - 1, sys.maxsize), (sys.maxsize, -sys.maxsize - 1)):
            for needle in (source, "", "a\0qa", "b\0qa", "a\0qb", "a", marker,
                           *("a\0" + m + "a" for m in markers)):
                before = sys.getrefcount(source), sys.getrefcount(needle)
                for direction in (-2**31, -1, 0, 1, 2**31 - 1):
                    method = str.endswith if direction > 0 else str.startswith
                    expected = method(plain, needle, low, high)
                    assert tail(source, needle, low, high, direction) == expected
                assert (sys.getrefcount(source), sys.getrefcount(needle)) == before

for invalid in ((None, "a"), ("a", None), (1, [])):
    try:
        tail(*invalid, 0, 1, 1)
    except TypeError:
        pass
    else:
        raise AssertionError(invalid)


class StoredOrder(str):
    def __lt__(self, other):
        raise AssertionError("the comparison uses Unicode storage")

    __gt__ = __eq__ = __lt__


# Compare every width pair. The 0x1ff/0x200 boundary distinguishes
# numeric ordering of BMP units from a little-endian byte comparison.
ordering = ("", "\0", "a", "a\0", "a\0z", "\xff", "\u0100", "\u01ff",
            "\u0200", "\ud800", "\uffff", "\U00010000", "\U0010ffff")
for left in ordering:
    alias = StoredOrder(left)
    assert compare(alias, alias) == 0
    for right in ordering:
        expected = (left > right) - (left < right)
        for prefix in ("", "a\0"):
            for a, b in ((prefix + left, StoredOrder(prefix + right)),
                         (StoredOrder(prefix + left), prefix + right)):
                before = sys.getrefcount(a), sys.getrefcount(b)
                assert compare(a, b) == expected
                assert (sys.getrefcount(a), sys.getrefcount(b)) == before

for a, b in ((None, "a"), ("a", 42), ([], {}), (None, None)):
    try:
        compare(a, b)
    except TypeError as error:
        assert str(error) == f"Can't compare {type(a).__name__} and {type(b).__name__}"
    else:
        raise AssertionError((a, b))


def ascii_order(s, raw):
    # A wide CPython string with an embedded zero stops at that point.
    other = raw.decode("ascii")
    if any(ord(ch) > 255 for ch in s):
        for left, right in zip(s, other):
            if left == "\0":
                return 1
            if left != right:
                return (left > right) - (left < right)
    return (s > other) - (s < other)


for s in ("", "\0", "a", "a\0b", "abc", "aÿ", "\0λ", "abλ", "ab\0λ",
          "a\0\ud800", "a\0🐍", "a\x7f\0🐍", "prefix\0suffix"):
    for raw in (b"", b"a", b"ab", b"abc", b"abd", b"a\x7f", b"prefixz"):
        for source in (s, StoredOrder(s)):
            before = sys.getrefcount(source)
            assert ascii_cmp(source, raw) == ascii_order(s, raw)
            assert sys.getrefcount(source) == before

# The native CPython fixture can allocate private rows via PyUnicode_New.
# The generated clients only use Limited API operations. Keep a raw
# reference until the writes are complete, without hashing or sharing.
make = c.pythonapi.PyUnicode_FromStringAndSize
make.argtypes, make.restype = [buf, size], c.c_void_p
write_char = c.pythonapi.PyUnicode_WriteChar
write_char.argtypes, write_char.restype = [c.c_void_p, size, char], integer
drop = c.pythonapi.Py_DecRef
drop.argtypes, drop.restype = [c.c_void_p], None
stored = lib["client_compare_ascii"]
stored.argtypes, stored.restype = [c.c_void_p, buf], integer
new = c.pythonapi.PyUnicode_New
new.argtypes, new.restype = [size, char], c.c_void_p


def private_text(source):
    private = new(len(source), max(map(ord, source)))
    try:
        for i, value in enumerate(source):
            assert write_char(private, i, ord(value)) == 0
        return private
    except BaseException:
        drop(private)
        raise


for marker in ("λ", "🐍"):
    private = private_text(marker + "\x01")
    try:
        assert write_char(private, 0, 0) == 0
        assert stored(private, b"a") == 1
        assert ascii_cmp("\0\x01", b"a") == -1
    finally:
        drop(private)

# A non-ASCII row can retain its storage class after the last non-ASCII
# character is overwritten. The UTF-8 equality fast paths consult the
# representation and cache even for two simple ASCII characters.
cache = c.pythonapi.PyUnicode_AsUTF8AndSize
cache.argtypes, cache.restype = [c.c_void_p, c.POINTER(size)], c.c_void_p
raw_equal = lib["client_equal_utf8"]
raw_equal.argtypes, raw_equal.restype = [c.c_void_p, buf], integer
raw_sized = lib["client_equal_size"]
raw_sized.argtypes, raw_sized.restype = [c.c_void_p, buf, size], integer
for marker in ("ÿ", "λ", "🐍"):
    private = private_text(marker + "b")
    try:
        assert write_char(private, 0, 97) == 0
        assert raw_equal(private, b"ab") == 0
        assert raw_sized(private, b"ab", 2) == 0
        n = size()
        ptr = cache(private, c.byref(n))
        assert n.value == 2 and c.string_at(ptr, 2) == b"ab"
        assert raw_equal(private, b"ab") == 1
        assert raw_sized(private, b"ab", 2) == 1
    finally:
        drop(private)

# Check every UTF-8 width boundary, a missing or mismatched byte at
# each position, and an unconsumed suffix. Exercise both the scalar
# loop on fresh private strings and the cache after forcing a view.
for source in ("\x7f\x80\u07ff\u0800\ud7ff\ue000\uffff\U00010000\U0010ffff",
               "ÿaÿ", "λ\0λ", "🐍🐍", "🐍abc"):
    raw = source.encode()
    cases = {raw, raw + b"\xff", raw + b"\0suffix"}
    for i, byte in enumerate(raw):
        cases.add(raw[:i])
        cases.add(raw[:i] + bytes([byte ^ 1]) + raw[i+1:])
    private = make(raw, len(raw))
    try:
        for warm in (False, True):
            if warm:
                n = size()
                ptr = cache(private, c.byref(n))
                assert n.value == len(raw) and c.string_at(ptr, n.value) == raw
            for candidate in cases:
                assert raw_sized(private, candidate, len(candidate)) == (candidate == raw)
                assert raw_equal(private, candidate) == (candidate.partition(b"\0")[0] == raw)
    finally:
        drop(private)

for point in (0xd800, 0xdbff, 0xdc00, 0xdfff):
    for source in (chr(point), "ab" + chr(point), "🐍" + chr(point)):
        raw = source.encode("utf-8", "surrogatepass")
        assert sized(source, raw, len(raw)) == 0
        assert equal(source, raw) == 0
