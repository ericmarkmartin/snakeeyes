"""Check exception class construction and import-error callback paths."""

import ctypes as c
import sys


lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p


def bind(name, *args):
    f = getattr(lib, "client_" + name)
    f.argtypes = args
    f.restype = c.py_object
    return f


create = bind("create", c.c_char_p, ptr, ptr)
document = bind("document", c.c_char_p, c.c_char_p, ptr, ptr)
set_import = bind("import", ptr, ptr, ptr)
set_subclass = bind("subclass", ptr, ptr, ptr, ptr)
capture = bind("capture", ptr)


def raised(kind, f, *args):
    try:
        f(*args)
    except kind as exc:
        assert type(exc) is kind
        return exc
    raise AssertionError(f"expected {kind.__name__}")


cls = create(b"pkg.child.Missing", None, None)
assert cls.__module__ == "pkg.child" and cls.__name__ == "Missing"
assert cls.__bases__ == (Exception,)
ns = {"tag": 42}
sub = document(b"pkg.Detail", b"detail", id(cls), id(ns))
assert sub.__bases__ == (cls,)
assert sub.__doc__ == ns["__doc__"] == "detail"
assert sub.__module__ == ns["__module__"] == "pkg"
assert sub.tag == 42

ns = {"__module__": "override", "__doc__": "old"}
bases = (ImportError,)
# An existing __module__ bypasses decoding the prefix.
other = document(b"\xff.Name", None, id(bases), id(ns))
assert other.__module__ == "override" and other.__doc__ == "old"
assert other.__bases__ == bases
ns = {}
raised(SystemError, document, b"unqualified", b"stored", None, id(ns))
assert ns == {"__doc__": "stored"}
raised(UnicodeDecodeError, document, b"unqualified", b"\xff", None, id(ns))
assert ns == {"__doc__": "stored"}
raised(UnicodeDecodeError, create, b"pkg.\xff", None, id(ns))
assert ns["__module__"] == "pkg"


class Meta(type):
    def __new__(mcls, name, bases, ns):
        if name == "Redirect":
            return 42
        return super().__new__(mcls, name, bases, ns)


class Alternate(Exception, metaclass=Meta):
    pass


assert create(b"pkg.Redirect", id(Alternate), None) == 42

msg, name, path = "could not load", "pkg", "/tmp/pkg"
err = raised(ImportError, set_import, id(msg), id(name), id(path))
assert err.msg is msg and err.name is name and err.path is path
assert err.args == (msg,)
default = capture(id(msg))
assert type(default) is ImportError and default.name is None and default.path is None
assert default.msg is msg
assert type(capture(None)) is TypeError
assert capture(id(None)).args == (None,)
raised(other, set_subclass, id(other), id(msg), None, None)
raised(TypeError, set_subclass, id(ValueError), id(msg), None, None)
raised(TypeError, set_subclass, id(ImportError), None, None, None)


class Broken(ImportError):
    def __init__(self, *args, **kwargs):
        assert args == (msg,)
        assert kwargs == {"name": name, "path": None, "name_from": None}
        raise RuntimeError("constructor failed")


class Redirect(ImportError):
    def __new__(cls, *args, **kwargs):
        return KeyError("different exception")


class Invalid(ImportError):
    def __new__(cls, *args, **kwargs):
        return 42


raised(RuntimeError, set_subclass, id(Broken), id(msg), id(name), None)
raised(KeyError, set_subclass, id(Redirect), id(msg), None, None)
raised(SystemError, set_subclass, id(Invalid), id(msg), None, None)
