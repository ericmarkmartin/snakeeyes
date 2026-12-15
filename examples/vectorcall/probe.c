/* Full CPython observer, deliberately separate from the Limited API library.
   A descriptor route sees the receiver as its first positional argument.
   A callable stored on the instance gets the receiver's storage as scratch. */
#include <Python.h>
#include <stddef.h>

PyObject *client_direct(PyObject *, PyObject *const *, size_t, PyObject *);
PyObject *client_method(PyObject *, PyObject *const *, size_t, PyObject *);
PyObject *client_method_zero(PyObject *, PyObject *);

struct observer {
    PyObject_HEAD
    vectorcallfunc vector;
};

static PyObject *instance;
static PyObject *sentinel;
static PyObject *expected_prefix;
static int fail;
static int seen;

static PyObject *observe(PyObject *self, PyObject *const *args,
                         size_t nargsf, PyObject *names)
{
    if (names != NULL || ++seen != 1) {
        Py_FatalError("unexpected callback");
    }
    if (expected_prefix) {
        if (nargsf != PY_VECTORCALL_ARGUMENTS_OFFSET || args[-1] != expected_prefix) {
            Py_FatalError("wrong writable prefix");
        }
        PyObject **cell = (PyObject **)args - 1;
        PyObject *old = *cell;
        *cell = self;
        if (fail) {
            PyErr_SetNone(PyExc_ValueError);
        }
        *cell = old;
    }
    else {
        if (nargsf != 1 || args[0] != instance) {
            Py_FatalError("incorrect forwarding of unbound call");
        }
        if (fail) {
            PyErr_SetNone(PyExc_ValueError);
        }
    }
    return fail ? NULL : Py_NewRef(instance);
}

static PyObject *bind_observer(PyObject *self, PyObject *obj, PyObject *owner)
{
    return obj == NULL ? Py_NewRef(self) : PyMethod_New(self, obj);
}

static PyTypeObject Observer = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "probe.Observer",
    .tp_basicsize = sizeof(struct observer),
    .tp_call = PyVectorcall_Call,
    .tp_descr_get = bind_observer,
    .tp_vectorcall_offset = offsetof(struct observer, vector),
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_VECTORCALL |
                Py_TPFLAGS_METHOD_DESCRIPTOR,
};

static void check(PyObject *r)
{
    if (seen != 1 || (fail ? r != NULL || !PyErr_ExceptionMatches(PyExc_ValueError)
                            : r != instance || PyErr_Occurred() != NULL)) {
        Py_FatalError("wrong result or exception");
    }
    Py_XDECREF(r);
    PyErr_Clear();
    seen = 0;
}

int main(void)
{
    Py_Initialize();
    if (PyType_Ready(&Observer) < 0 ||
        PyRun_SimpleString("class Box: pass\nbox = Box()\n") != 0) {
        return 1;
    }
    struct observer *o = PyObject_New(struct observer, &Observer);
    if (o == NULL) return 1;
    o->vector = observe;
    PyObject *fn = (PyObject *)o;
    PyObject *main = PyImport_AddModule("__main__");
    instance = PyObject_GetAttrString(main, "box");
    PyObject *cls = PyObject_GetAttrString(main, "Box");
    PyObject *bound = PyUnicode_FromString("bound");
    PyObject *unbound = PyUnicode_FromString("unbound");
    sentinel = PyUnicode_FromString("scratch");
    if (!instance || !cls || !bound || !unbound || !sentinel ||
        PyObject_SetAttr(instance, bound, fn) < 0 ||
        PyObject_SetAttr(cls, unbound, fn) < 0) {
        return 1;
    }
    for (fail = 0; fail < 2; ++fail) {
        PyObject *slots[2] = {sentinel, instance};
        expected_prefix = sentinel;
        check(client_direct(fn, slots + 1, PY_VECTORCALL_ARGUMENTS_OFFSET, NULL));
        expected_prefix = instance;
        check(client_method(bound, slots + 1, 1 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL));
        check(client_method_zero(bound, instance));
        expected_prefix = NULL;
        check(client_method(unbound, slots + 1, 1 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL));
        check(client_method_zero(unbound, instance));
        if (slots[0] != sentinel || slots[1] != instance) return 1;
    }
    Py_DECREF(sentinel);
    Py_DECREF(bound);
    Py_DECREF(unbound);
    Py_DECREF(cls);
    Py_DECREF(instance);
    Py_DECREF(fn);
    return Py_FinalizeEx() < 0;
}
