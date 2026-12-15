"""Exercise dispatch and the observable extent of each search."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
membership = (lib.client_contains, lib.client_in)
for client in (*membership, lib.client_count, lib.client_index):
    client.argtypes = [ctypes.py_object, ctypes.py_object]
    client.restype = ctypes.c_int if client in membership else ctypes.c_ssize_t


class Custom:
    def __contains__(self, value):
        return False

    def __iter__(self):
        yield from (0, 1, 1)

    def count(self, value):
        raise AssertionError("called the Python count method")

    def index(self, value):
        raise AssertionError("called the Python index method")


for client in membership:
    assert client(Custom(), 1) == 0
    assert client(iter([]), 1) == 0

assert lib.client_index(Custom(), 1) == 1
assert lib.client_count(Custom(), 1) == 2
assert lib.client_count([], 1) == 0
try:
    lib.client_index([], 1)
except ValueError:
    pass
else:
    raise AssertionError("absent index succeeded")


class Identity:
    def __eq__(self, other):
        raise AssertionError("identity should short-circuit equality")


item = Identity()
for client in (*membership, lib.client_index):
    it = iter([item, 7])
    assert client(it, item) == (1 if client in membership else 0)
    assert next(it) == 7
assert lib.client_count([item, item], item) == 2

failure = LookupError("comparison failed")


class Fails:
    def __eq__(self, other):
        assert lib.client_count((1, 1), 1) == 2
        raise failure


for client in (*membership, lib.client_count, lib.client_index):
    try:
        client(iter([Fails()]), 0)
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("lost equality error")

# Both C argument values can point at the same object.
recursive = []
recursive.append(recursive)
assert lib.client_index(recursive, recursive) == 0
recursive.clear()

count_if_present = lib.client_count_if_present
count_if_present.argtypes = [ctypes.py_object, ctypes.py_object]
count_if_present.restype = ctypes.c_ssize_t

# A membership search on a one-shot iterator consumes the first hit.
assert count_if_present([1, 2, 1, 1], 1) == 3
assert count_if_present(iter([1, 2, 1, 1]), 1) == 2
assert count_if_present(iter([1]), 1) == 0
assert count_if_present(Custom(), 1) == 0


class NoIteration:
    def __contains__(self, value):
        return False

    def __iter__(self):
        raise AssertionError("searched a second time after a miss")


assert count_if_present(NoIteration(), 1) == 0


class Growing(list):
    def __contains__(self, value):
        self.extend([value, value])
        return True


assert count_if_present(Growing([1]), 1) == 3
for values in ([Fails()], [0, Fails()]):
    try:
        count_if_present(iter(values), 0)
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("lost an error in one of the searches")


# Descriptor targets and answers have separate lifetimes. CPython's
# target release runs before the truth test. Releasing that answer
# can in turn change the subsequent Count operation.
events = []


class Answer:
    def __init__(self, source, key):
        self.source = source
        self.key = key

    def __bool__(self):
        events.append("truth")
        return True

    def __del__(self):
        events.append("release answer")
        self.source.items.append(self.key)


class ContainsTarget:
    def __init__(self, source):
        self.source = source

    def __call__(self, key):
        events.append("invoke")
        return Answer(self.source, key)

    def __del__(self):
        events.append("release target")


class ContainsDescriptor:
    def __get__(self, obj, owner):
        events.append("bind")
        return ContainsTarget(obj)


class LateCount:
    __contains__ = ContainsDescriptor()

    def __init__(self):
        self.items = []

    def __iter__(self):
        events.append("iter")
        return iter(self.items)


assert count_if_present(LateCount(), item) == 1
assert events == ["bind", "invoke", "release target", "truth", "release answer", "iter"]


class GetterFailure:
    def __get__(self, obj, owner):
        raise failure


class Broken(Custom):
    __contains__ = GetterFailure()


class Disabled(Custom):
    __contains__ = None


class BadTruth:
    def __bool__(self):
        raise failure


class BrokenAnswer(NoIteration):
    def __contains__(self, key):
        return BadTruth()


class BadIter:
    def __iter__(self):
        raise TypeError("original")


class OtherError:
    def __iter__(self):
        raise failure


for client in (*membership, count_if_present):
    for obj in (Broken(), BrokenAnswer(), OtherError()):
        try:
            client(obj, 1)
        except LookupError as error:
            assert error is failure
            error.__traceback__ = None
        else:
            raise AssertionError("lost callback failure")
    for obj, expected in ((BadIter(), "not iterable"), (Disabled(), "not a container")):
        try:
            client(obj, 1)
        except TypeError as error:
            assert expected in str(error), str(error)
        else:
            raise AssertionError("missing search diagnostic")

# The disabled slot does not disable iteration.
assert lib.client_count(Disabled(), 1) == 2
assert lib.client_index(Broken(), 1) == 1


class Ephemeral:
    def __eq__(self, other):
        assert other is item
        events.append("compare")
        return False

    def __del__(self):
        events.append("release item")


class LooseIterator:
    def __init__(self):
        self.first = True

    def __iter__(self):
        return self

    def __next__(self):
        if self.first:
            self.first = False
            return Ephemeral()
        events.append("next")
        raise StopIteration


for client in (*membership, lib.client_count):
    events.clear()
    assert client(LooseIterator(), item) == 0
    assert events == ["compare", "release item", "next"]
