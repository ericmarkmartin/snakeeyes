"""Code evaluation through the Limited API, including callback failures."""

import builtins
import ctypes as c
import sys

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


def call(fn, args=(), keywords=(), defs=(), kwdefs=None):
    pairs = [x for pair in keywords for x in pair]
    cells = fn.__closure__
    return extended(fn.__code__, fn.__globals__, None, packed(args), len(args),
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
