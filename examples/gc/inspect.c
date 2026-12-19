#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_untrack(PyObject *);
void client_gc_del(PyObject *);
Py_ssize_t client_collect(void);
Py_ssize_t client_collect_clear_pending(void);

/* A minimal GC heap type with no per-instance fields. Its only outgoing
   reference is the heap type. Release that after the allocation. */
static int freed;

static int traverse(PyObject *self, visitproc visit, void *arg)
{
    return visit((PyObject *)Py_TYPE(self), arg);
}

static void deallocate(PyObject *self)
{
    PyTypeObject *type = Py_TYPE(self);
    client_untrack(self);
    client_gc_del(self);
    freed++;
    Py_DecRef((PyObject *)type);
}

PyObject *make_gc_type(void)
{
    static PyType_Slot slots[] = {
        {Py_tp_new, PyType_GenericNew},
        {Py_tp_dealloc, deallocate},
        {Py_tp_traverse, traverse},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakeeyes.GCExample",
        .basicsize = sizeof(PyObject),
        .flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
        .slots = slots
    };
    return PyType_FromSpec(&spec);
}

int freed_count(void)
{
    return freed;
}

int same_error_after_collect(PyObject *error)
{
    PyErr_SetRaisedException(Py_NewRef(error));
    Py_ssize_t result = client_collect();
    PyObject *saved = PyErr_GetRaisedException();
    int ok = result >= 0 && saved == error;
    Py_XDECREF(saved);
    return ok;
}

/* Supply a live exception instance and compare it with the returned
   indicator while the saved reference still belongs to this adapter. */
Py_ssize_t checked_clear_pending(PyObject *error)
{
    PyErr_SetRaisedException(Py_NewRef(error));
    Py_ssize_t count = client_collect_clear_pending();
    PyObject *saved = PyErr_GetRaisedException();
    int same = saved == error;
    Py_XDECREF(saved);
    return same ? count : -2;
}
