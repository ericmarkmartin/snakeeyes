"""Call each constructor with a runtime-assembled, terminated slot array."""
import ctypes as c
import sys
import types
import warnings

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
obj = c.py_object


class Slot(c.Structure):
    _fields_ = [("slot", c.c_int), ("pfunc", ptr)]


class Spec(c.Structure):
    _fields_ = [("name", c.c_char_p), ("basic", c.c_int), ("item", c.c_int),
                ("flags", c.c_uint), ("slots", c.POINTER(Slot))]


def make_spec(*slots, basic=0):
    array = (Slot * (len(slots) + 1))(*(Slot(*s) for s in slots))
    return Spec(b"snakeeyes.Box", basic, 0, 0, array)


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = args
    return fn


spec = c.POINTER(Spec)
simple = bind("client_from_spec", obj, spec)
with_bases = bind("client_with_bases", obj, spec, ptr)
from_module = bind("client_from_module", obj, ptr, spec, ptr)
from_meta = bind("client_from_metaclass", obj, ptr, ptr, spec, ptr)
ready = bind("client_ready", c.c_int, obj)
module_for = bind("associated_module", ptr, obj)
extension_size = bind("extension_size", c.c_ssize_t, obj)
seven = bind("seven_ptr", ptr)()

box = make_spec((45, seven))
Box = simple(box)
assert len(Box()) == 7 and Box.__bases__ == (object,)
assert Box.__module__ == "snakeeyes" and Box.__name__ == "Box"
assert ready(Box) == ready(Box) == 0
assert ready(object) == 0


class Base:
    pass


class Other:
    pass


# Explicit arguments override slots. The tuple slot wins over tp_base.
bases = (Base,)
implicit = make_spec((48, id(Other)), (49, id(bases)), (45, seven))
assert simple(implicit).__bases__ == bases
assert simple(make_spec((48, id(Other)))).__bases__ == (Other,)
assert with_bases(implicit, id(Other)).__bases__ == (Other,)
assert with_bases(box, id(bases)).__bases__ == bases
assert with_bases(box, None).__bases__ == (object,)

module = types.ModuleType("associated")
Extended = from_module(id(module), make_spec((45, seven), basic=-17), id(bases))
assert extension_size(Extended) == 32
assert module_for(Extended) == id(module)
assert len(Extended()) == 7


class Meta(type):
    pass


Explicit = from_meta(id(Meta), id(module), box, None)
assert type(Explicit) is Meta and module_for(Explicit) == id(module)
assert len(Explicit()) == 7


class Custom(type):
    def __new__(mcls, name, bases, attrs):
        return super().__new__(mcls, name, bases, attrs)


class Parent(metaclass=Custom):
    pass


def fails(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


fails(TypeError, from_meta, id(Custom), None, box, None)
fails(TypeError, from_meta, None, None, box, id(Parent))
with warnings.catch_warnings():
    warnings.simplefilter("error", DeprecationWarning)
    fails(DeprecationWarning, with_bases, box, id(Parent))

for invalid in (-1, 82):
    fails(RuntimeError, simple, make_spec((invalid, seven)))
fails(SystemError, simple, make_spec((49, id(Other))))
fails(TypeError, with_bases, box, id(1234))
