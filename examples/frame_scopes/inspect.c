#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_builtins(void);
PyObject *client_globals(void);
PyObject *client_frame_builtins(void);
PyObject *client_frame_globals(void);
PyObject *client_hold_globals(void);
PyObject *client_locals(void);
PyFrameObject *client_frame(void);

/* ctypes consumes a strong reference for each py_object result. */
PyObject *inspect_builtins(void)
{
    return Py_XNewRef(client_builtins());
}

PyObject *inspect_globals(void)
{
    return Py_XNewRef(client_globals());
}

PyObject *inspect_locals(void)
{
    return Py_XNewRef(client_locals());
}

PyObject *inspect_frame(void)
{
    return Py_XNewRef((PyObject *)client_frame());
}

PyObject *inspect_pending(PyObject *error)
{
    PyErr_SetRaisedException(Py_NewRef(error));
    PyObject *b = client_frame_builtins();
    PyObject *g = client_frame_globals();
    PyObject *held = client_hold_globals();
    int same = b == client_builtins() && g == client_globals() && held == g;
    Py_XDECREF(b);
    Py_XDECREF(g);
    Py_XDECREF(held);
    PyObject *pending = PyErr_GetRaisedException();
    if (same && pending)
        return pending;
    Py_XDECREF(pending);
    PyErr_SetString(PyExc_AssertionError, "namespace or indicator changed");
    return NULL;
}
