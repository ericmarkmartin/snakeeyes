"""Exercise missing results, borrowed inputs, ownership, and error policies."""
import ctypes
import sys
from types import MappingProxyType

lib = ctypes.PyDLL(sys.argv[1])
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None
failure = RuntimeError("lookup failed")
marker = object()
events = []


class Temporary:
    def __del__(self):
        events.append("released")


class Source:
    def lookup(self, key, missing):
        if key == "found":
            return marker
        if key == "none":
            return None
        if key == "temporary":
            return Temporary()
        if key == "failure":
            raise failure
        if key == "wrong":
            raise KeyError(key) if missing is AttributeError else AttributeError(key)
        raise missing(key)

    def __getattr__(self, key):
        return self.lookup(key, AttributeError)

    def __getitem__(self, key):
        return self.lookup(key, KeyError)


obj = Source()


def function(name, result_type):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [ctypes.py_object, ctypes.py_object]
    fn.restype = result_type
    return fn


def raises(fn, key, expected):
    try:
        fn(obj, key)
    except expected as exc:
        if expected is RuntimeError:
            assert exc is failure
    else:
        raise AssertionError("expected a lookup error")


for kind, missing, other in (("attr", AttributeError, KeyError), ("item", KeyError, AttributeError)):
    get = function(kind, ctypes.c_void_p)
    optional = function("optional_" + kind, ctypes.c_void_p)
    checked = function("has_" + kind + "_checked", ctypes.c_int)
    legacy = function("has_" + kind, ctypes.c_int)

    for fn in (get, optional):
        before = sys.getrefcount(marker)
        ptr = fn(obj, "found")
        assert ptr == id(marker) and sys.getrefcount(marker) == before + 1
        decref(ptr)
        assert sys.getrefcount(marker) == before
        ptr = fn(obj, "none")
        assert ptr == id(None)
        decref(ptr)

    raises(get, "missing", missing)
    assert optional(obj, "missing") is None
    for fn in (checked, legacy):
        assert fn(obj, "missing") == 0
        assert fn(obj, "none") == 1
        events.clear()
        assert fn(obj, "temporary") == 1
        assert events == ["released"]

    for fn in (get, optional, checked):
        raises(fn, "failure", RuntimeError)
        raises(fn, "wrong", other)

    reported = []
    old_hook = sys.unraisablehook
    try:
        sys.unraisablehook = lambda report: reported.append(report.exc_value)
        assert legacy(obj, "failure") == 0
        assert reported == [failure]
    finally:
        sys.unraisablehook = old_hook


# CPython uses the dictionary storage lookup directly for exact dicts.
# A KeyError in a hash callback therefore reaches the checked caller.
key_error = KeyError("hash callback")


class BrokenKey:
    def __hash__(self):
        raise key_error


class Mapping(dict):
    pass


key = BrokenKey()
optional = function("optional_item", ctypes.c_void_p)
checked = function("has_item_checked", ctypes.c_int)
legacy = function("has_item", ctypes.c_int)
for fn in [optional, checked]:
    try:
        fn({}, key)
    except KeyError as exc:
        assert exc is key_error
    else:
        raise AssertionError("exact-dict lookup swallowed the hash callback error")
assert optional(Mapping(), key) is None
assert checked(Mapping(), key) == 0
reported = []
old_hook = sys.unraisablehook
try:
    sys.unraisablehook = lambda report: reported.append(report.exc_value)
    assert legacy({}, key) == 0
    assert reported == [key_error]
finally:
    sys.unraisablehook = old_hook


class RawKey:
    def __index__(self):
        raise AssertionError("used sequence conversion on the mapping path")


class ReturnsKey:
    def __getitem__(self, key):
        return key


class ClassSource:
    def __class_getitem__(cls, key):
        return cls, key


class Meta(type):
    def __getitem__(cls, key):
        return key


class Both(ClassSource, metaclass=Meta):
    def __class_getitem__(cls, key):
        raise AssertionError("ignored the metaclass mapping slot")


class Disabled:
    __class_getitem__ = None


class Raising:
    def __class_getitem__(cls, key):
        raise failure


get_item = function("item", ctypes.py_object)
key = RawKey()
assert get_item(ReturnsKey(), key) is key
assert get_item(Both, key) is key
assert get_item(ClassSource, key) == (ClassSource, key)
assert get_item(type, int) == type[int]
for receiver, expected in ((Disabled, TypeError), (Raising, RuntimeError)):
    try:
        get_item(receiver, key)
    except expected as error:
        if expected is RuntimeError:
            assert error is failure
    else:
        raise AssertionError("accepted a disabled or failing class method")


# Clearing a missing exception, releasing a hit and reporting a failure
# can each reenter a presence check before the outer call returns.
class AbsentKey(KeyError):
    def __del__(self):
        events.append(("cleared", nested_check(obj, "found")))


class AbsentName(AttributeError):
    def __del__(self):
        events.append(("cleared", nested_check(obj, "found")))


class ReentrantValue:
    def __del__(self):
        events.append(("released", nested_check(obj, "missing")))


class ReentrantSource:
    def __getitem__(self, key):
        if key == "temporary":
            return ReentrantValue()
        raise AbsentKey(key)

    def __getattr__(self, name):
        if name == "temporary":
            return ReentrantValue()
        raise AbsentName(name)


def report_reentrant(report):
    events.append((report.exc_value, nested_check(obj, "found")))


subject = ReentrantSource()
for kind in ("attr", "item"):
    nested_check = function("has_" + kind + "_checked", ctypes.c_int)
    reporting_check = function("has_" + kind, ctypes.c_int)
    for check in (nested_check, reporting_check):
        events.clear()
        assert check(subject, "missing") == 0
        assert events == [("cleared", 1)]
        events.clear()
        assert check(subject, "temporary") == 1
        assert events == [("released", 0)]

    old_hook = sys.unraisablehook
    try:
        sys.unraisablehook = report_reentrant
        events.clear()
        assert reporting_check(obj, "failure") == 0
        assert events == [(failure, 1)]
    finally:
        sys.unraisablehook = old_hook


# The hook slot captures a descriptor before calling __getattribute__.
# Binding is delayed until the primary has failed and its error is gone.
hook_events = []


class PrimaryMiss(AttributeError):
    def __del__(self):
        hook_events.append("clear")


def fresh_fallback(self, name):
    hook_events.append("new")
    return self


def old_target(name):
    hook_events.append("old")
    return name


class OriginalDescriptor:
    def __get__(self, instance, owner):
        assert vars(owner)["__getattr__"] is fresh_fallback
        hook_events.append("bind")
        return old_target

    def __del__(self):
        hook_events.append("retire")


def switching_receiver():
    class Subject:
        __getattr__ = OriginalDescriptor()

        def __getattribute__(self, name):
            hook_events.append("primary")
            type(self).__getattr__ = fresh_fallback
            raise PrimaryMiss(name)

    return Subject()


hook_key = "requested_name"
for label in ("attr", "optional_attr"):
    read = function(label, ctypes.c_void_p)
    subject = switching_receiver()
    wrapped = ctypes.py_object(subject)  # Avoid ctypes probing the subject's __class__.
    hook_events.clear()
    pointer = read(wrapped, hook_key)
    assert pointer == id(hook_key)
    decref(pointer)
    assert hook_events == ["primary", "clear", "bind", "old", "retire"]
    hook_events.clear()
    pointer = read(wrapped, hook_key)
    assert pointer == id(subject)
    decref(pointer)
    assert hook_events == ["primary", "clear", "new"]


for label in ("has_attr", "has_attr_checked"):
    wrapped = ctypes.py_object(switching_receiver())
    hook_events.clear()
    assert function(label, ctypes.c_int)(wrapped, hook_key) == 1
    assert hook_events == ["primary", "clear", "bind", "old", "retire"]


class ForbiddenFallback:
    def __get__(self, instance, owner):
        raise AssertionError("bound the fallback without a miss")


class HitOrError:
    __getattr__ = ForbiddenFallback()

    def __getattribute__(self, name):
        if name == "hit":
            return marker
        raise failure


read = function("optional_attr", ctypes.c_void_p)
pointer = read(ctypes.py_object(HitOrError()), "hit")
assert pointer == id(marker)
decref(pointer)
try:
    read(ctypes.py_object(HitOrError()), "bad")
except RuntimeError as exc:
    assert exc is failure
else:
    raise AssertionError("suppressed a non-matching primary error")


class DescriptorMissing:
    def __get__(self, instance, owner):
        hook_events.append("descriptor")
        raise PrimaryMiss("missing")


class GenericPrimary:
    data = DescriptorMissing()

    def __getattr__(self, name):
        hook_events.append("fallback")
        return self


subject = GenericPrimary()
for key, expected in (("plain", ["fallback"]), ("data", ["descriptor", "clear", "fallback"])):
    hook_events.clear()
    pointer = read(subject, key)
    assert pointer == id(subject)
    decref(pointer)
    assert hook_events == expected


# A proxy delegates to ordinary subscripting. The outer optional path
# classifies KeyError even when it came from hashing a key in a dict.
backing = {}
proxy = MappingProxyType(backing)
raw_item = function("item", ctypes.c_void_p)


class CallbackMiss(KeyError):
    pass


class MutatingKey:
    def __init__(self, exc):
        self.exc = exc

    def __hash__(self):
        backing["calls"] = backing.get("calls", 0) + 1
        raise self.exc


def failed_once(op, receiver, key):
    before = backing.get("calls", 0)
    try:
        op(receiver, key)
    except Exception as exc:
        assert exc is key.exc
    else:
        raise AssertionError("expected the original callback error")
    assert proxy["calls"] == before + 1


key = MutatingKey(CallbackMiss("hash failed"))
for op in (raw_item, optional, checked):
    failed_once(op, backing, key)
failed_once(raw_item, proxy, key)
assert optional(proxy, key) is None
assert checked(proxy, key) == 0
reported = []
old_hook = sys.unraisablehook
try:
    sys.unraisablehook = lambda report: reported.append(report.exc_value)
    assert legacy(proxy, key) == 0
    assert reported == []
    assert legacy(backing, key) == 0
    assert reported == [key.exc]
    assert proxy["calls"] == 8
    bad = MutatingKey(failure)
    for op in (raw_item, optional, checked):
        failed_once(op, proxy, bad)
    assert legacy(proxy, bad) == 0
    assert reported == [key.exc, failure]
    assert proxy["calls"] == 12
finally:
    sys.unraisablehook = old_hook


# The successful branch transfers one root, which the presence wrappers
# release. A subsequent lookup must consult the current backing mapping.
backing["hit"] = marker
before = sys.getrefcount(marker)
for op in (raw_item, optional):
    pointer = op(proxy, "hit")
    assert pointer == id(marker) and sys.getrefcount(marker) == before + 1
    decref(pointer)
for op in (checked, legacy):
    assert op(proxy, "hit") == 1
    assert sys.getrefcount(marker) == before
del backing["hit"]
assert optional(proxy, "hit") is None


class Synthesizing(dict):
    def __missing__(self, key):
        return key


synthetic = MappingProxyType(Synthesizing())
pointer = optional(synthetic, marker)
assert pointer == id(marker)
decref(pointer)



# Promote the backing dictionary through a self-reference. The two
# presence APIs must release their temporary result before returning.
table = {"other": marker}
table["self"] = table
view = MappingProxyType(table)
address = id(table)
before = sys.getrefcount(table)
for op in (checked, legacy):
    assert op(view, "self") == 1
    assert sys.getrefcount(table) == before
del table
pointer = raw_item(view, "self")
assert pointer == address
owner = ctypes.cast(pointer, ctypes.py_object).value
decref(pointer)
del owner["self"]
assert optional(view, "self") is None
try:
    raw_item(view, "self")
except KeyError as exc:
    assert exc.args == ("self",)
else:
    raise AssertionError("removed key still visible through the proxy")
del view
assert owner == {"other": marker}
