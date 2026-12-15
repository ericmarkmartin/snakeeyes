"""Test actual subtype checks, unchanged slots and promotion of a borrowed result."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
obj = c.py_object
slot = c.POINTER(ptr)


def bind(name, *args, result=c.c_int):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [obj, c.c_char_p, *args]
    fn.restype = result
    return fn


def rejected(fn, *args):
    try:
        fn(*args)
    except TypeError:
        return
    raise AssertionError("accepted incompatible object")


builtin = bind("builtin", slot)
checked = bind("checked", obj, slot)
pair = bind("checked_pair", obj, slot, slot)
hold = bind("checked_hold", obj, result=obj)


class Bytes(bytes):
    def __bytes__(self):
        raise AssertionError("unexpected bytes conversion")


class Buffer(bytearray):
    def __len__(self):
        raise AssertionError("unexpected length lookup")


class Text(str):
    def __str__(self):
        raise AssertionError("unexpected text conversion")


inputs = (None, 17, b"x", Bytes(b"x"), "y", Text("y"), bytearray(), Buffer(), memoryview(b"x"))
for fmt, target in ((b"O", object), (b"S", bytes), (b"Y", bytearray), (b"U", str)):
    for value in inputs:
        dest = ptr(99)
        if issubclass(type(value), target):
            assert builtin((value,), fmt + b":test", c.byref(dest)) == 1
            assert dest.value == id(value)
        else:
            rejected(builtin, (value,), fmt, c.byref(dest))
            assert dest.value == 99
    dest = ptr(99)
    assert builtin((), b"|" + fmt, c.byref(dest)) == 1
    assert dest.value == 99


class Rejecting(type):
    def __instancecheck__(cls, item):
        raise AssertionError("unexpected dynamic type check")


class Parent(metaclass=Rejecting):
    pass


class Child(Parent):
    pass


class Imposter:
    @property
    def __class__(self):
        raise AssertionError("unexpected __class__ lookup")


for value in (Parent(), Child()):
    dest = ptr(100)
    assert checked((value,), b"O!", Parent, c.byref(dest)) == 1
    assert dest.value == id(value)
    assert hold((value,), b"O!", Parent) is value
    first, second = ptr(111), ptr(222)
    rejected(pair, (value, memoryview(b"x")), b"O!S", Parent, c.byref(first), c.byref(second))
    assert (first.value, second.value) == (id(value), 222)
    other = Bytes(b"x")
    assert pair((value, other), b"O!S", Parent, c.byref(first), c.byref(second)) == 1
    assert (first.value, second.value) == (id(value), id(other))

for invalid in ((Imposter(),), (), (Child(), Child()), (None,)):
    dest = ptr(100)
    rejected(checked, invalid, b"O!", Parent, c.byref(dest))
    assert dest.value == 100
    rejected(hold, invalid, b"O!", Parent)

first, second = ptr(111), ptr(222)
rejected(pair, (Imposter(), b"ok"), b"O!S", Parent, c.byref(first), c.byref(second))
assert (first.value, second.value) == (111, 222)

args = (Child(),)
ref = weakref.ref(args[0])
kept = hold(args, b"O!:keep", Parent)
del args
gc.collect()
assert ref() is kept
del kept
gc.collect()
assert ref() is None
