"""Verify slot selection, conversion failures and concrete vs abstract slices."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, index = c.py_object, c.c_void_p, c.c_ssize_t


def bind(name, args, result=obj):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


concat = bind("concat", [obj, obj])
iconcat = bind("iconcat", [obj, obj])
repeat = bind("repeat", [obj, index])
irepeat = bind("irepeat", [obj, index])
fast = bind("fast", [obj, c.c_char_p])
fast_twice = bind("fast_twice", [obj, c.c_char_p])
new = bind("slice_new", [ptr] * 3)
concrete = bind("list_slice", [obj, index, index])
tuples = bind("tuple_slice", [obj, index, index])
abstract = bind("sequence_slice", [obj, index, index])
delete = bind("delete_slice", [obj, index, index], c.c_int)
assign = bind("set_slice", [obj, index, index, ptr], c.c_int)
splice = bind("list_set_slice", [obj, index, index, ptr], c.c_int)

xs = [1]
assert concat(xs, [2]) == [1, 2] and xs == [1]
assert iconcat(xs, [3]) is xs and xs == [1, 3]
assert repeat(xs, -5) == []
assert irepeat(xs, 2) is xs and xs == [1, 3, 1, 3]


class Numeric:
    def __add__(self, other):
        return "added"

    def __mul__(self, count):
        return count


class Seq(Numeric):
    def __getitem__(self, key):
        return key

    def __iadd__(self, other):
        return "in place"


assert concat(Seq(), Seq()) == "added"
assert iconcat(Seq(), Seq()) == "in place"
assert repeat(Seq(), -2) == -2
for fn, args in [(concat, (Seq(), Numeric())), (repeat, (Numeric(), 3))]:
    try:
        fn(*args)
    except TypeError:
        pass
    else:
        raise AssertionError("unexpected numeric fallback")

for convert in fast, fast_twice:
    for x in ([1], (1,)):
        count = sys.getrefcount(x)
        same = convert(x, b"message")
        assert same is x and sys.getrefcount(x) == count + 1
        del same
        assert sys.getrefcount(x) == count
    assert convert(iter(xs), b"message") == xs


def broken():
    yield 1
    raise TypeError("during iteration")


for x, message in [(42, "not iterable"), (broken(), "during iteration")]:
    try:
        fast(x, b"not iterable")
    except TypeError as error:
        assert str(error) == message
    else:
        raise AssertionError("expected conversion error")

assert new(None, None, None) == slice(None)
start, stop, step = object(), object(), 0
s = new(id(start), id(stop), id(step))
assert s.start is start and s.stop is stop and s.step == 0
assert abstract(Seq(), -3, -1) == slice(-3, -1)
pair = (1, 2)
count = sys.getrefcount(pair)
whole = tuples(pair, -1, sys.maxsize)
assert whole is pair and sys.getrefcount(pair) == count + 1
del whole
assert sys.getrefcount(pair) == count
assert tuples(pair, 2, 1) == ()

# A negative stop on an exact empty receiver normalizes to a full span.
empty = ()
assert tuples(empty, -sys.maxsize - 1, -1) is empty
assert tuples(pair, len(pair), sys.maxsize) is empty

# A partial copy keeps its own reference for each occurrence.
member = object()
source = (None, member, member, None)
before = sys.getrefcount(member)
part = tuples(source, 1, 3)
assert len(part) == 2 and part[0] is part[1] is member
assert sys.getrefcount(member) == before + 2
del part
assert sys.getrefcount(member) == before
assert tuples(source, 3, -1) is empty
assert sys.getrefcount(member) == before

try:
    tuples([], 0, 0)
except SystemError as error:
    assert str(error).endswith("Objects/tupleobject.c:435: bad argument to internal function")
else:
    raise AssertionError("non-tuple receiver was accepted")
assert concrete(xs, -2, -1) == [] and abstract(xs, -2, -1) == [1]
assert delete(xs, -2, -1) == 0 and xs == [1, 3, 3]
ys = [8, 9]
assert assign(xs, -2, -1, id(ys)) == 0 and xs == [1, 8, 9, 3]
assert splice(xs, 1, 3, None) == 0 and xs == [1, 3]
assert splice(xs, 1, 1, id(xs)) == 0 and xs == [1, 1, 3, 3]


def mutate():
    xs[:] = [6]
    yield 7


source = mutate()
assert splice(xs, 2, 4, id(source)) == 0 and xs == [6, 7]


observed = []


class Retired:
    def __del__(self):
        observed.append(list(xs))
        xs.append(9)


xs = [Retired(), 2]
replacement = [3, 4]
assert splice(xs, 0, 1, id(replacement)) == 0
assert observed == [[3, 4, 2]] and xs == [3, 4, 2, 9]


# A repeated item retains its identity in every copy. The original
# input and the published result can subsequently be changed separately.
item = object()
original = [item]
product = repeat(original, 3)
assert product is not original and len(product) == 3
assert all(value is item for value in product)
original.clear()
assert product[2] is item
assert iconcat(product, product) is product
assert len(product) == 6 and all(value is item for value in product)

pair = (item, object())
for operation in repeat, irepeat:
    assert operation(pair, 1) is pair
for operation in concat, iconcat:
    assert operation((), pair) is pair and operation(pair, ()) is pair

for operation in repeat, irepeat:
    source = [1, 2]
    try:
        operation(source, sys.maxsize)
    except MemoryError:
        assert source == [1, 2]
    else:
        raise AssertionError("overflowing repeat succeeded")


class OnClear:
    def __init__(self, index):
        self.index = index

    def __del__(self):
        observed.append((self.index, list(clearing)))
        if self.index == 2:
            clearing.append(item)


for count in 0, -1:
    observed = []
    clearing = [OnClear(1), OnClear(2)]
    answer = irepeat(clearing, count)
    assert answer is clearing and answer == [item]
    assert observed == [(2, []), (1, [item])]



def check_fast_acquisition(fast):
    events = []
    token = object()
    stop = None
    issue = None

    def visit(stage):
        events.append(stage)
        if stop == stage:
            raise issue

    class Cursor:
        def __iter__(self):
            visit("again")
            return iter((token, token))

        def __next__(self):
            raise AssertionError("advanced the wrong iterator")

        def __length_hint__(self):
            visit("hint")
            return "invalid" if stop == "invalid hint" else 1

        def __del__(self):
            events.append("release")

    class Input(tuple):
        def __iter__(self):
            visit("open")
            return Cursor()

    source = Input((1,))
    message = b"expected an iterable"
    count = sys.getrefcount(source)
    for _ in range(2):
        events.clear()
        result = fast(source, message)
        assert type(result) is list and result == [token, token]
        assert events == ["open", "again", "hint", "release"]
        assert sys.getrefcount(source) == count

    # A TypeError in the hint call requests the default estimate.
    # A malformed hint is a separate validation error which propagates.
    stop, issue = "hint", TypeError("optional")
    events.clear()
    assert fast(source, message) == [token, token]
    issue.__traceback__ = None
    assert events == ["open", "again", "hint", "release"]
    stop = "invalid hint"
    try:
        fast(source, message)
    except TypeError as error:
        assert "__length_hint__" in str(error)
    else:
        raise AssertionError("invalid hint accepted")

    for stop, issue, changed in (
        ("open", TypeError("first"), True),
        ("open", LookupError("first"), False),
        ("again", TypeError("second"), False),
        ("hint", LookupError("hint"), False),
    ):
        events.clear()
        try:
            fast(source, message)
        except (LookupError, TypeError) as error:
            if changed:
                assert error is not issue and str(error) == message.decode()
            else:
                assert error is issue
            error.__traceback__ = None
            issue.__traceback__ = None
        else:
            raise AssertionError(f"missing error from {stop}")
        assert events.count("release") == (stop != "open")
        assert sys.getrefcount(source) == count


check_fast_acquisition(fast)
check_fast_acquisition(fast_twice)


def check_splice_reentry():
    """The source runs before clipping. Cleanup sees the installed list."""
    target, events = [], []
    marker = object()

    class Source:
        fail = False

        def __iter__(self):
            target.append(self)
            events.append(("append", len(target)))
            if self.fail:
                raise MemoryError("source stopped")
            yield self

    class Watch:
        def __del__(self):
            events.append(("drop", len(target)))
            target.append(target[0])

    source = Source()
    target[:] = [Watch(), marker]
    assert splice(target, 0, 2, id(source)) == 0
    assert events == [("append", 3), ("drop", 2)]
    assert target == [source, source, source]

    events.clear()
    target[:] = [marker, marker]
    assert splice(target, 2, 3, id(source)) == 0
    assert events == [("append", 3)]
    assert target == [marker, marker, source]

    events.clear()
    source.fail = True
    target[:] = [marker, marker]
    try:
        splice(target, 0, 2, id(source))
    except MemoryError as error:
        assert str(error) == "source stopped"
    else:
        raise AssertionError("expected conversion failure")
    assert target == [marker, marker, source] and events == [("append", 3)]

    # The second removed occurrence still prevents finalization while
    # the first one is dropped.
    events.clear()
    target[:] = [Watch()] * 2 + [marker]
    assert splice(target, 0, 2, None) == 0
    assert events == [("drop", 1)] and target == [marker, marker]

    class Numbered:
        def __init__(self, number):
            self.number = number

        def __del__(self):
            events.append((self.number, len(target)))
            target.append(self.number)

    for size in (8, 9, 12):
        events.clear()
        target[:] = [Numbered(i) for i in range(size)] + [marker]
        assert splice(target, -sys.maxsize - 1, size, None) == 0
        assert events == [(i, size - i) for i in reversed(range(size))]
        assert target == [marker] + list(reversed(range(size)))

    # Deleting the whole row also installs the empty shape first.
    events.clear()
    target[:] = [Numbered(i) for i in range(10)]
    assert splice(target, -sys.maxsize - 1, sys.maxsize, None) == 0
    assert events == [(i, 9 - i) for i in reversed(range(10))]
    assert target == list(reversed(range(10)))
    target.clear()


check_splice_reentry()


# Concrete slicing reads the stored fields even when a subclass
# overrides the corresponding Python-level operations.
class Stored:
    def __getitem__(self, key):
        raise AssertionError("custom subscript")

    def __iter__(self):
        raise AssertionError("custom iterator")

    def __len__(self):
        raise AssertionError("custom length")


class ListRow(Stored, list):
    pass


class TupleRow(Stored, tuple):
    pass


marker = object()
payload = ListRow([marker, marker, object()])
initial = sys.getrefcount(marker)
copy = concrete(payload, -3, 2)
assert type(copy) is list and copy[0] is marker and copy[1] is marker
assert sys.getrefcount(marker) == initial + 2
payload[0] = object()
assert copy[0] is marker and sys.getrefcount(marker) == initial + 1
del copy
assert sys.getrefcount(marker) == initial - 1
blank = concrete(payload, 2, 1)
assert blank == [] and concrete(payload, 2, 1) is not blank

source = TupleRow((marker, marker, object()))
initial = sys.getrefcount(marker)
copy = tuples(source, -1, sys.maxsize)
assert type(copy) is tuple and copy is not source
assert copy[0] is marker and copy[1] is marker
assert sys.getrefcount(marker) == initial + 2
assert tuples(source, 2, 1) is tuples(copy, 1, 1)
del copy
assert sys.getrefcount(marker) == initial


def check_fast_aliasing():
    # The input and its acquired iterator are identical. Only the two
    # result occurrences should keep it alive after both calls.
    issue = TypeError("raised by next")

    class Stream:
        def __init__(self, fail):
            self.steps = 2
            self.opens = 0
            self.fail = fail

        def __iter__(self):
            self.opens += 1
            return self

        def __length_hint__(self):
            return 1

        def __next__(self):
            if self.steps:
                self.steps -= 1
                return self
            if self.fail:
                raise issue
            raise StopIteration

    for call in (fast, fast_twice):
        source = Stream(False)
        before = sys.getrefcount(source)
        result = call(source, b"A")
        assert source.opens == 2 and result[0] is source and result[1] is source
        assert sys.getrefcount(source) == before + 2
        del result
        assert sys.getrefcount(source) == before

        source = Stream(True)
        before = sys.getrefcount(source)
        try:
            call(source, b"A")
        except TypeError as error:
            assert error is issue
            error.__traceback__ = None
        else:
            raise AssertionError("lost the failure after two yields")
        assert source.opens == 2 and sys.getrefcount(source) == before


check_fast_aliasing()
