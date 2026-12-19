#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_set_trace(PyObject *, PyObject *);
void client_context_to_cause(PyObject *);
void client_set_context(PyObject *, PyObject *);
void client_protected_clear(PyObject *);

/* Keep both the status and exception available before ctypes propagates it. */
int inspect_delete_trace(PyObject *exc)
{
    int status = client_set_trace(exc, NULL);
    int ok = status == -1 && PyErr_Occurred() && PyErr_ExceptionMatches(PyExc_TypeError);
    PyErr_Clear();
    return ok;
}

int inspect_pending(PyObject *exc, PyObject *pending)
{
    PyErr_SetRaisedException(Py_NewRef(pending));
    client_context_to_cause(exc);
    PyObject *after = PyErr_GetRaisedException();
    int same = after == pending;
    Py_DecRef(after);
    return same;
}

/* The replacement is pending as well. Assigning it consumes the
   caller's new reference, independently of the indicator's root. */
int inspect_context_assignment(PyObject *exc, PyObject *replacement)
{
    PyErr_SetRaisedException(Py_NewRef(replacement));
    client_set_context(exc, Py_NewRef(replacement));
    PyObject *after = PyErr_GetRaisedException();
    int same = after == replacement;
    Py_XDECREF(after);
    return same;
}

/* The saved exception can be the context consumed by the inner clear. */
int inspect_protected_clear(PyObject *exc, PyObject *pending)
{
    PyErr_SetRaisedException(Py_NewRef(pending));
    client_protected_clear(exc);
    PyObject *after = PyErr_GetRaisedException();
    int same = after == pending;
    Py_DecRef(after);
    return same;
}

/* Use the generated client itself as a finalizer. The test supplies a
   weak-referenceable Python exception base and inherits its layout. */
PyObject *inspect_finalizer_type(PyObject *base)
{
    static PyType_Slot slots[] = {
        {Py_tp_finalize, client_protected_clear},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakeeyes.ClearOnFinalize",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots
    };
    return PyType_FromSpecWithBases(&spec, base);
}

int inspect_finalize_pending(PyObject *cls, PyObject *target)
{
    if (PyType_GetSlot((PyTypeObject *)cls, Py_tp_finalize) != client_protected_clear) {
        return 0;
    }
    PyObject *owner = PyObject_CallNoArgs(cls);
    if (owner == NULL) {
        return 0;
    }
    client_set_context(owner, Py_NewRef(target));
    PyErr_SetRaisedException(Py_NewRef(target));
    Py_DecRef(owner);
    PyObject *after = PyErr_GetRaisedException();
    int same = after == target;
    Py_DecRef(after);
    return same;
}
