"""Keep private slots outside Python until even the hidden slot is filled."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, obj, index = c.c_void_p, c.py_object, c.c_ssize_t


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, args
    return fn


desc = bind("descriptor", ptr)
create_type = bind("client_type", obj, ptr)
new = bind("client_new", ptr, obj)
fill = bind("client_fill", None, ptr, index, ptr)
get = bind("client_get", ptr, ptr, index)
install = bind("client_install", ptr, ptr, index, ptr)
field_ref = bind("client_field_ref", ptr, ptr, index)
acquire = bind("acquire", ptr, obj)
publish = bind("publish", obj, ptr)

row_type = create_type(desc())
assert issubclass(row_type, tuple)
assert row_type.n_sequence_fields == 2 and row_type.n_fields == 3
assert row_type.n_unnamed_fields == 1 and row_type.__match_args__ == ("first",)
assert row_type.extra.__doc__ == "Hidden from ordinary tuple operations"
raw = new(row_type)
assert raw is not None
values = [object(), object(), object()]
before = [sys.getrefcount(value) for value in values]
for i, x in enumerate(values):
    assert get(raw, i) is None and field_ref(raw, i) is None
    if i == 0:
        fill(raw, i, acquire(x))
    else:
        assert install(raw, i, acquire(x)) == id(x)
    assert get(raw, i) == id(x)
del x

row = publish(raw)
assert row.first is values[0] and row.extra is values[2]
assert len(row) == 2 and row[:] == tuple(values[:2])
assert [sys.getrefcount(x) for x in values] == [n + 1 for n in before]
try:
    row.extra = None
except AttributeError:
    pass
else:
    raise AssertionError("members must be read-only")

strong = publish(field_ref(id(row), 2))
assert strong is values[2]
del row
assert [sys.getrefcount(x) for x in values] == before[:2] + [before[2] + 1]
del strong
assert [sys.getrefcount(x) for x in values] == before
