"""Code evaluation through the Limited API, including callback failures."""

import builtins
import ctypes as c
import gc
import sys
import types
import weakref

lib = c.PyDLL(sys.argv[1])


def bind(name, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = c.py_object
    return f


obj, nullable, array = c.py_object, c.c_void_p, c.POINTER(c.py_object)
evaluate = bind("client_eval", obj, obj, nullable)
in_globals = bind("client_in_globals", obj, obj)
capture = bind("client_capture", obj, obj)
extended = bind("client_extended", obj, obj, nullable, array, c.c_int, array,
                c.c_int, array, c.c_int, nullable, nullable)

checked = bind("client_checked_extended", *extended.argtypes)

code = compile("result = x + y", "<eval>", "exec")
scope = {"x": 40, "y": 2}
local = {"x": 17}
assert evaluate(code, scope, id(local)) is None
assert local["result"] == 19 and "result" not in scope
assert evaluate(code, scope, None) is None and scope["result"] == 42
scope["x"] = 5
assert in_globals(code, scope) is None and scope["result"] == 7
assert "__builtins__" not in scope

code = compile("len(x)", "<eval>", "eval")
scope = {"x": "abc"}
assert capture(code, scope) == 3
scope["__builtins__"] = builtins
assert evaluate(code, scope, None) == 3
scope["__builtins__"] = {"len": lambda x: x.upper()}
assert in_globals(code, scope) == "ABC"
scope["__builtins__"] = {}
assert isinstance(capture(code, scope), NameError)

failure = RuntimeError("evaluation failed")


def fail():
    raise failure


code = compile("fail()", "<failure>", "eval")
try:
    evaluate(code, {"fail": fail}, None)
except RuntimeError as e:
    assert e is failure
else:
    raise AssertionError("execution error was lost")
assert capture(code, {"fail": fail}) is failure


class Collision:
    def __hash__(self):
        return hash("__builtins__")

    def __eq__(self, other):
        raise failure


assert capture(compile("1", "<lookup>", "eval"), {Collision(): 0}) is failure


def packed(values):
    return (obj * len(values))(*values) if values else None


def call(fn, args=(), keywords=(), defs=(), kwdefs=None, *, api=extended):
    pairs = [x for pair in keywords for x in pair]
    cells = fn.__closure__
    return api(fn.__code__, fn.__globals__, None, packed(args), len(args),
               packed(pairs), len(keywords), packed(defs), len(defs),
               None if kwdefs is None else id(kwdefs),
               None if cells is None else id(cells))


def factory(marker):
    def target(a, b, *, c, d):
        return a, b, c, d, marker

    return target


token = object()
target = factory(token)
assert call(target, (1,), [("d", 4), ("c", 3)], (2,)) == (1, 2, 3, 4, token)
assert call(target, (1, 2), kwdefs={"c": 3, "d": 4}) == (1, 2, 3, 4, token)
assert call(lambda: 17) == 17
for keywords in [[("a", 2)], [(123, 4)], [("c", 1), ("c", 2)], []]:
    try:
        call(target, (1,), keywords)
    except TypeError:
        pass
    else:
        raise AssertionError("invalid arguments accepted")


# A colliding key installs a module during builtins lookup. The freshly
# constructed function retains the selected dictionary across eviction.
class Marker:
    pass


class InstallBuiltins:
    def __hash__(self):
        return hash("__builtins__")

    def __eq__(self, other):
        if other != "__builtins__":
            return False
        del namespace[self]
        module = types.ModuleType("injected")
        module.marker = Marker()
        observers.append(weakref.ref(module.marker))
        namespace["__builtins__"] = module
        return False


def evict():
    del namespace["__builtins__"]


observers = []
namespace = {InstallBuiltins(): 0, "evict": evict}
select = compile("(evict(), marker)[1]", "<replacement>", "eval")
selected = evaluate(select, namespace, None)
assert "__builtins__" not in namespace
assert len(observers) == 1 and observers[0]() is selected
del selected
gc.collect()
assert observers[0]() is None

# Null locals, explicit globals and a distinct mapping all give the
# caller a fresh reference, independent of any temporary function.
get_locals = compile("locals()", "<locals>", "eval")
namespace, local = {}, {}
assert evaluate(get_locals, namespace, None) is namespace
assert evaluate(get_locals, namespace, id(namespace)) is namespace
assert evaluate(get_locals, namespace, id(local)) is local

try:
    evaluate((lambda required: required).__code__, namespace, None)
except TypeError as error:
    assert "required" in str(error)
else:
    raise AssertionError("missing positional argument accepted")


# One object occurs in a positional slot, both keywords and both
# positional defaults. The closure and keyword defaults are independent.
def alias_target(control):
    def select(a, b, c, *, left, right):
        assert a is b is c is left is right
        if control[0]:
            raise RuntimeError("body")
        return c

    return select


def check_aliases(api):
    control = [False]
    function = alias_target(control)
    value = Marker()
    witness = weakref.ref(value)

    def invoke(second):
        return call(function, (value,), [("left", value), (second, value)],
                    (value, value), {}, api=api)

    original = sys.getrefcount(value)
    for key, error in (("left", TypeError), ("right", RuntimeError)):
        control[0] = error is RuntimeError
        try:
            invoke(key)
        except error as caught:
            if error is TypeError:
                assert "multiple values" in str(caught)
            else:
                assert str(caught) == "body"
        else:
            raise AssertionError("expected extended evaluation to raise")
        gc.collect()
        assert sys.getrefcount(value) == original

    control[0] = False
    result = invoke("right")
    assert result is value
    assert sys.getrefcount(value) == original + 1
    del value
    assert witness() is result
    del result
    gc.collect()
    assert witness() is None


check_aliases(extended)
check_aliases(checked)

# The indicator already set by the evaluator takes priority over any
# allocation diagnostic. The exact exception instance must survive.
try:
    call(fail, api=checked)
except RuntimeError as error:
    assert error is failure
else:
    raise AssertionError("checked evaluation lost the original exception")

# The positional array borrows the first cell of the defaults array.
# Raw address words do not retain extra Python references. Locals keep
# the backing objects alive through all calls and final observations.
def check_shared_storage(api):
    control = [False]
    fn = alias_target(control)
    value = Marker()
    witness = weakref.ref(value)
    original = sys.getrefcount(value)
    left, right = "left", "right"
    defaults = (c.c_void_p * 2)(id(value), id(value))
    keywords = (c.c_void_p * 4)(id(left), id(value), id(left), id(value))
    args = c.cast(defaults, array)
    kws = c.cast(keywords, array)
    kwdefs = {}
    assert sys.getrefcount(value) == original

    def invoke():
        return api(fn.__code__, fn.__globals__, None, args, 1, kws, 2,
                   args, 2, id(kwdefs), id(fn.__closure__))

    for name, error in ((left, TypeError), (right, RuntimeError)):
        control[0] = error is RuntimeError
        keywords[2] = id(name)
        try:
            invoke()
        except error as caught:
            if error is TypeError:
                assert "multiple values" in str(caught)
            else:
                assert str(caught) == "body"
        else:
            raise AssertionError("expected rejection in shared storage")
        gc.collect()
        assert sys.getrefcount(value) == original
        assert defaults[:] == [id(value)] * 2
        assert keywords[:] == [id(left), id(value), id(name), id(value)]

    control[0] = False
    result = invoke()
    assert result is value
    assert sys.getrefcount(value) == original + 1
    assert defaults[:] == [id(value)] * 2
    assert keywords[:] == [id(left), id(value), id(right), id(value)]
    del args, kws, keywords, defaults, value
    assert witness() is result
    del result
    gc.collect()
    assert witness() is None


check_shared_storage(extended)
check_shared_storage(checked)
