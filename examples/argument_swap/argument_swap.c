#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* Keep the arguments installed by the setter, even if a finalizer
   replaces them again during disposal of the previous tuple. */
PyObject *client_args_before_drop(PyObject *receiver, PyObject *value)
{
    PyObject *held = PyException_GetArgs(receiver);
    PyException_SetArgs(receiver, value);
    PyObject *answer = PyException_GetArgs(receiver);
    Py_DecRef(held);
    return answer;
}

/* Observe the actual arguments after dropping the saved tuple. */
PyObject *client_args_after_drop(PyObject *receiver, PyObject *value)
{
    PyObject *held = PyException_GetArgs(receiver);
    PyException_SetArgs(receiver, value);
    Py_DecRef(held);
    PyObject *answer = PyException_GetArgs(receiver);
    return answer;
}

/* Called with two borrowed references while the previous tuple drains.
   Keep both temporary owners until the setter has published its edge. */
void client_replace_args(PyObject *receiver, PyObject *value)
{
    PyObject *held = PyException_GetArgs(receiver);
    PyObject *copy = Py_NewRef(value);
    PyException_SetArgs(receiver, copy);
    Py_DecRef(copy);
    Py_DecRef(held);
}
