#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_set_trace(PyObject *, PyObject *);
void client_context_to_cause(PyObject *);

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
