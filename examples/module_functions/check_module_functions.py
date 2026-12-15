"""Methods, module-name snapshots, rejection and partial assignment."""

import ctypes as c
import sys
from types import ModuleType

lib = c.PyDLL(sys.argv[1])
table = lib.inspect_table
table.argtypes = (c.c_int,)
table.restype = c.c_void_p
add = lib.client_add
error = lib.inspect_error
add.argtypes = error.argtypes = (c.py_object, c.c_void_p)
error.restype = c.py_object
ordinary, rejected, static, empty, malformed, repeated = map(table, range(6))

module = ModuleType("ordinary")
assert add(module, ordinary) == 0
assert module.owner() is module and module.owner.__self__ is module
assert module.owner.__module__ is module.__name__
assert module.owner.__doc__ == "Get the owner."
value = object()
assert module.echo(value) is value
assert error(module, empty) is None
assert error(module, ordinary) is None
assert add(module, repeated) == 0 and module.same(value) is value

assert type(error(module, rejected)) is ValueError
assert module.before() is module
assert not hasattr(module, "bad") and not hasattr(module, "after")
assert type(error(module, static)) is ValueError and not hasattr(module, "stat")
assert type(error(module, malformed)) is SystemError and not hasattr(module, "bad")
assert type(error(object(), empty)) is TypeError
module.__name__ = 42
assert type(error(module, empty)) is SystemError
del module.__name__
assert type(error(module, ordinary)) is SystemError


class Renaming(ModuleType):
    def __setattr__(self, key, value):
        if key == "owner":
            self.__name__ = "renamed"
        super().__setattr__(key, value)


renamed = Renaming("original")
assert add(renamed, ordinary) == 0
assert renamed.__name__ == "renamed"
assert renamed.owner.__module__ == renamed.echo.__module__ == "original"


class Refusing(ModuleType):
    def __setattr__(self, key, value):
        if key == "echo":
            raise PermissionError("second method")
        super().__setattr__(key, value)


partial = Refusing("partial")
assert type(error(partial, ordinary)) is PermissionError
assert partial.owner() is partial and not hasattr(partial, "echo")
