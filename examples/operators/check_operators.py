"""Exercise every operation and the shared runtime dispatch rules."""
import ctypes
import operator
import sys

lib = ctypes.PyDLL(sys.argv[1])


def function(name):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [ctypes.py_object, ctypes.py_object]
    fn.restype = ctypes.py_object
    return fn


for name, op in (
    ("Add", operator.add), ("Subtract", operator.sub), ("Multiply", operator.mul),
    ("TrueDivide", operator.truediv), ("FloorDivide", operator.floordiv),
    ("Remainder", operator.mod), ("Lshift", operator.lshift), ("Rshift", operator.rshift),
    ("And", operator.and_), ("Or", operator.or_), ("Xor", operator.xor),
):
    for prefix in ("", "InPlace"):
        assert function(prefix + name)(-21, 4) == op(-21, 4)
assert function("Divmod")(-21, 4) == (-6, 3)

events = []


class Matrix:
    def __matmul__(self, other):
        events.append("normal")
        return other

    def __imatmul__(self, other):
        events.append("in-place")
        return NotImplemented


class Subclass(Matrix):
    def __rmatmul__(self, other):
        events.append("reflected")
        return NotImplemented


a, b = Matrix(), Subclass()
for prefix in ("", "InPlace"):
    events.clear()
    assert function(prefix + "MatrixMultiply")(a, b) is b
    assert events == (["in-place"] if prefix else []) + ["reflected", "normal"]

failure = ValueError("operator failed")


class Fail:
    def __add__(self, other):
        raise failure


class Right:
    def __radd__(self, other):
        raise AssertionError("continued after a raised exception")


try:
    function("Add")(Fail(), Right())
except ValueError as error:
    assert error is failure
else:
    raise AssertionError("lost the original error")


class Decline:
    def __iadd__(self, other):
        type(self).__add__ = lambda self, other: None
        return NotImplemented


assert function("InPlaceAdd")(Decline(), 1) is None
assert function("Add")([1], [2]) == [1, 2]
assert function("Multiply")(3, [1]) == [1, 1, 1]
assert function("InPlaceMultiply")(3, [1]) == [1, 1, 1]
items = [1]
before = sys.getrefcount(items)
returned = function("InPlaceAdd")(items, [2])
assert returned is items and items == [1, 2]
assert sys.getrefcount(items) == before + 1
del returned
assert sys.getrefcount(items) == before
assert function("InPlaceMultiply")(items, 2) is items
assert items == [1, 2, 1, 2]

try:
    function("Subtract")(object(), object())
except TypeError:
    pass
else:
    raise AssertionError("unsupported operands succeeded")

for power in (lib.client_power, lib.client_ipower):
    power.argtypes = [ctypes.py_object] * 3
    power.restype = ctypes.py_object
    assert power(2, 10, None) == 1024
    assert power(3, 4, 5) == 1
    assert power(3, -1, 7) == 5
    try:
        power(3, 4, 0)
    except ValueError:
        pass
    else:
        raise AssertionError("zero modulus succeeded")


class Counter:
    def __init__(self, target, result):
        self.target = target
        self.result = result

    def __index__(self):
        self.target.append(2)
        if self.result is failure:
            raise failure
        return self.result


for count in 2, -1, failure:
    target = [1]
    try:
        result = function("Multiply")(Counter(target, count), target)
    except ValueError as error:
        assert count is failure and error is failure
    else:
        assert result == [1, 2] * count and result is not target
    assert target == [1, 2]

    target = [1]
    try:
        function("InPlaceMultiply")(Counter(target, count), target)
    except TypeError:
        assert target == [1]
    else:
        raise AssertionError("unexpected right repeat for a heap type")


lib.make_power_type.argtypes = [ctypes.py_object, ctypes.c_int]
lib.make_power_type.restype = ctypes.py_object
LeftPower = lib.make_power_type(list, 0)
RightPower = lib.make_power_type(LeftPower, 1)
for power in lib.client_power, lib.client_ipower:
    x = LeftPower()
    y, z = RightPower(), RightPower()
    assert power(x, y, z) is x
    assert x == [2, 1, 2] and y == [] and z == []


class Reflected:
    def __init__(self, label, result):
        self.label = label
        self.result = result

    def __get__(self, obj, owner):
        if obj is None:
            events.append(("class", self.label))
            return self
        raise AssertionError("used a stale reflected method")

    def __ne__(self, other):
        events.append(("compare", self.label, other.label))
        if self.result is failure:
            raise failure
        if self.result:
            Derived.__radd__ = replacement
        return self.result


def replacement(self, other):
    events.append("replacement")
    return self


class Base:
    def __add__(self, other):
        events.append("forward")
        return self


class Derived(Base):
    pass


for different in True, False, failure:
    Base.__radd__ = Reflected("base", different)
    Derived.__radd__ = Reflected("derived", False)
    left, right = Base(), Derived()
    events.clear()
    try:
        value = function("Add")(left, right)
    except ValueError as error:
        assert different is failure and error is failure
        tail = []
    else:
        assert different is not failure and value is (right if different else left)
        tail = ["replacement" if different else "forward"]
    assert events == [
        ("class", "derived"), ("class", "base"), ("compare", "base", "derived")
    ] + tail

del Derived.__radd__
events.clear()
assert function("Add")(left, right) is left
assert events == [("class", "base"), ("class", "base"), "forward"]


class BrokenOperator:
    def __get__(self, obj, owner):
        raise failure


class BadGetter:
    __add__ = BrokenOperator()


try:
    function("Add")(BadGetter(), Right())
except ValueError as error:
    assert error is failure
else:
    raise AssertionError("ignored the failing operator descriptor")


class ChangeClass:
    def __add__(self, other):
        other.__class__ = ChangeClass
        return NotImplemented

    def __radd__(self, other):
        raise AssertionError("tried reverse dispatch on equal classes")


changed = Right()
try:
    function("Add")(ChangeClass(), changed)
except TypeError:
    assert type(changed) is ChangeClass
else:
    raise AssertionError("accepted a declined operation")


class Power:
    def __ipow__(self, exponent):
        events.append(("in-place", exponent))
        return NotImplemented

    def __pow__(self, exponent, modulus):
        events.append(("forward", exponent, modulus))
        return modulus


class Exponent(Power):
    def __rpow__(self, *args):
        raise AssertionError("tried reverse power with a modulus")


events.clear()
exponent = Exponent()
assert lib.client_ipower(Power(), exponent, 7) == 7
assert events == [("in-place", exponent), ("forward", exponent, 7)]
