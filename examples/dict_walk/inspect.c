#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_ssize_t client_entry_count(PyObject *);
PyObject *client_next_value(PyObject *, Py_ssize_t *);

/* Native regression adapter. Work entirely inside C while an exception
   is pending, then return to ctypes with the indicator cleared. The
   caller supplies a valid exception instance and a one-entry dictionary
   whose only value is the same object. */
int inspect_pending_cursor(PyObject *d, PyObject *error)
{
    Py_ssize_t pos = 0;
    PyErr_SetRaisedException(Py_NewRef(error));
    Py_ssize_t count = client_entry_count(d);
    PyObject *after_count = PyErr_GetRaisedException();
    PyErr_SetRaisedException(Py_NewRef(error));
    PyObject *item = client_next_value(d, &pos);
    PyObject *after_item = PyErr_GetRaisedException();
    Py_ssize_t saved = pos;
    PyErr_SetRaisedException(Py_NewRef(error));
    PyObject *end = client_next_value(d, &pos);
    PyObject *after_end = PyErr_GetRaisedException();
    int ok = count == 1 && item == error && end == NULL && pos == saved &&
             after_count == error && after_item == error && after_end == error;
    Py_XDECREF(after_count);
    Py_XDECREF(after_item);
    Py_XDECREF(after_end);
    Py_XDECREF(item);
    Py_XDECREF(end);
    return ok;
}
