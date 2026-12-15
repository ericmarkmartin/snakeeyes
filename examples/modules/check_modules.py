"""Check namespace storage, text loans and module reference transfers."""
import ctypes as c
import sys
from types import ModuleType

lib = c.PyDLL(sys.argv[1])
obj, ptr, string, status = c.py_object, c.c_void_p, c.c_char_p, c.c_int


def function(name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = args
    return fn


def fails(error, fn, *args):
    try:
        fn(*args)
    except error as exc:
        return exc
    raise AssertionError(f"expected {error} from {fn.__name__}")


new = function("client_new_module", obj, string)
named = function("client_new_named", obj, obj)
namespace = function("client_module_dict", ptr, obj)
name = function("client_module_name", obj, obj)
filename = function("client_module_file", obj, obj)
name_bytes = function("client_name_bytes", ptr, obj)
file_bytes = function("client_file_bytes", ptr, obj)
definition = function("client_module_def", ptr, obj)
state = function("client_module_state", ptr, obj)
set_doc = function("client_set_doc", status, obj, string)
add_type = function("client_add_type", status, obj, obj)
add_int = function("client_add_int", status, obj, string, c.c_long)
add_string = function("client_add_string", status, obj, string, string)
add = function("inspect_add", status, status, obj, string, obj)
null_add = function("inspect_null", status, obj, obj)
add_ref = function("client_add_ref", status, obj, string, obj)

label = "mod.🐍"
m = named(label)
assert type(m) is ModuleType
assert name(m) is label
assert name(new(label.encode())) == label
assert vars(m) == {"__name__": label, "__doc__": None, "__package__": None,
                   "__loader__": None, "__spec__": None}
assert state(m) is definition(m) is None
assert definition(sys) is not None
fails(UnicodeDecodeError, new, b"\xff")
before = sys.getrefcount(vars(m))
assert namespace(m) == id(vars(m))
assert sys.getrefcount(vars(m)) == before
for fn in [filename, file_bytes]:
    fails(SystemError, fn, m)
m.__file__ = "dir/π\0tail.py"
for fn, value in [(file_bytes, m.__file__), (name_bytes, label)]:
    data = value.encode()
    assert c.string_at(fn(m), len(data) + 1) == data + b"\0"
assert filename(m) is m.__file__
for attr, getter, reader in [("__name__", name, name_bytes), ("__file__", filename, file_bytes)]:
    old = vars(m)[attr]
    for bad in [42, None]:
        vars(m)[attr] = bad
        fails(SystemError, getter, m)
        fails(SystemError, reader, m)
    vars(m)[attr] = "\ud800"
    assert getter(m) == "\ud800"
    fails(UnicodeEncodeError, reader, m)
    vars(m)[attr] = old

assert add_int(m, b"big", -(2**63)) == 0 and m.big == -(2**63)
assert add_string(m, "π".encode(), label.encode()) == 0 and m.π == label
assert add_type(m, dict) == 0 and m.dict is dict
assert set_doc(m, "description 🐍".encode()) == 0 and m.__doc__ == "description 🐍"
fails(UnicodeDecodeError, set_doc, m, b"\xff")
assert m.__doc__ == "description 🐍"

value = object()
for mode in range(4):
    before = sys.getrefcount(value)
    assert add(mode, m, b"v", value) == 0 and m.v is value
    assert sys.getrefcount(value) == before + 1
    del m.v
    assert sys.getrefcount(value) == before
    fails(UnicodeDecodeError, add, mode, m, b"\xff", value)
    assert sys.getrefcount(value) == before
    fails(TypeError, add, mode, 42, b"v", value)
    assert sys.getrefcount(value) == before

assert null_add(m, RuntimeError("already failed")) == 1
assert "absent" not in vars(m)
fails(SystemError, add_ref, m, b"absent", obj())

events = []


class Old:
    def __del__(self):
        events.append(m.v)
        m.v = "replaced"


for mode in range(4):
    events.clear()
    before = sys.getrefcount(value)
    m.v = Old()
    assert add(mode, m, b"v", value) == 0
    assert events == [value] and m.v == "replaced"
    events.clear()
    assert sys.getrefcount(value) == before


class Override(ModuleType):
    def __setattr__(self, key, value):
        events.append(key)
        raise RuntimeError(key)

    def __getattribute__(self, key):
        if key in {"__name__", "__dict__"}:
            raise AssertionError(key)
        return super().__getattribute__(key)


child = Override("sub")
events.clear()
assert name(child) == "sub" and add(0, child, b"key", None) == 0
assert namespace(child) == id(ModuleType.__getattribute__(child, "__dict__"))
assert not events
fails(RuntimeError, set_doc, child, b"intercepted")
assert events == ["__doc__"]
