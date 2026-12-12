/* Native test adapter. ctypes.PyDLL propagates a pending exception before
   Python can inspect the return value. Take both observations inside C. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_conversion_error(PyObject *receiver);

int inspect_conversion(PyObject *receiver)
{
    PyObject *result = client_conversion_error(receiver);
    PyObject *pending = PyErr_Occurred();
    int status = result != pending ? -1 :
                 result == NULL ? 0 :
                 result == PyExc_TypeError ? 1 :
                 result == PyExc_OverflowError ? 2 : -1;
    PyErr_Clear();
    return status;
}

PyObject *client_clear_and_check(void);

/* Give the indicator the only owning reference to a new exception. */
int inspect_clear_finalizer(PyObject *exception_type)
{
    PyObject *exc = PyObject_CallNoArgs(exception_type);
    if (exc == NULL)
        return -1;
    PyErr_SetRaisedException(exc);
    return client_clear_and_check() == NULL && PyErr_Occurred() == NULL;
}

PyObject *client_restore_and_check(void);

int inspect_restore(PyObject *exc)
{
    if (exc != Py_None)
        PyErr_SetRaisedException(Py_NewRef(exc));
    PyObject *before_type = PyErr_Occurred();
    PyObject *result = client_restore_and_check();
    PyObject *pending = PyErr_GetRaisedException();
    int ok = result == before_type && pending == (exc == Py_None ? NULL : exc);
    Py_XDECREF(pending);
    return ok;
}
