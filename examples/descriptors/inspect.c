#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(sizeof(PyMemberDef) == 40 && _Alignof(PyMemberDef) == 8 &&
               offsetof(PyMemberDef, name) == 0 &&
               offsetof(PyMemberDef, type) == 8 &&
               offsetof(PyMemberDef, offset) == 16 &&
               offsetof(PyMemberDef, flags) == 24 &&
               offsetof(PyMemberDef, doc) == 32, "member fields");
_Static_assert(sizeof(PyGetSetDef) == 40 && _Alignof(PyGetSetDef) == 8 &&
               offsetof(PyGetSetDef, name) == 0 &&
               offsetof(PyGetSetDef, get) == 8 &&
               offsetof(PyGetSetDef, set) == 16 &&
               offsetof(PyGetSetDef, doc) == 24 &&
               offsetof(PyGetSetDef, closure) == 32, "get-set fields");
_Static_assert(Py_READONLY == 1 && Py_AUDIT_READ == 2 && Py_RELATIVE_OFFSET == 8,
               "member flags");

typedef struct {
    PyObject_HEAD
    long n;
} Item;

PyObject *inspect_type(void)
{
    static PyType_Slot slots[] = {
        {Py_tp_new, PyType_GenericNew},
        {0, NULL}
    };
    static PyType_Spec spec = {
        "test.Item", sizeof(Item), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots
    };
    return PyType_FromSpec(&spec);
}

static PyObject *echo(PyObject *self, PyObject *value)
{
    return Py_NewRef(value);
}

static PyObject *who(PyObject *self, PyObject *ignored)
{
    return Py_NewRef(self);
}

static PyObject *definer(PyObject *self, PyTypeObject *cls, PyObject *const *args,
                         size_t n, PyObject *keys)
{
    return Py_NewRef((PyObject *)cls);
}

static long tag = 19;

static PyObject *read_tag(PyObject *self, void *closure)
{
    return PyLong_FromLong(*(long *)closure);
}

static int set_tag(PyObject *self, PyObject *value, void *closure)
{
    if (!value) {
        ((Item *)self)->n = *(long *)closure;
        return 0;
    }
    long n = PyLong_AsLong(value);
    if (n == -1 && PyErr_Occurred()) {
        return -1;
    }
    ((Item *)self)->n = n;
    return 0;
}

static PyMethodDef methods[] = {
    {"echo", echo, METH_O, "Return the argument."},
    {"who", who, METH_CLASS | METH_NOARGS, NULL},
    {"bad", echo, METH_NOARGS | METH_O, NULL},
    {"bad\xff", echo, METH_O, NULL},
    {"definer", _PyCFunction_CAST(definer), METH_METHOD | METH_FASTCALL | METH_KEYWORDS, NULL}
};

static PyMemberDef members[] = {
    {"n", Py_T_LONG, offsetof(Item, n), Py_AUDIT_READ, "Stored number."},
    {"bad", Py_T_LONG, 0, Py_RELATIVE_OFFSET, NULL}
};

static PyGetSetDef properties[] = {
    {"tag", read_tag, NULL, "The tag.", &tag},
    {"sink", NULL, set_tag, NULL, &tag}
};

PyMethodDef *inspect_method(unsigned i) { return &methods[i]; }
PyMemberDef *inspect_member(unsigned i) { return &members[i]; }
PyGetSetDef *inspect_getset(unsigned i) { return &properties[i]; }
