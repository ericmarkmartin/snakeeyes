#define Py_LIMITED_API 0x030D0000
#include <Python.h>

const char *client_exception_name(PyObject *receiver)
{
    return PyExceptionClass_Name(receiver);
}

PyObject *client_args(PyObject *receiver)
{
    return PyException_GetArgs(receiver);
}

PyObject *client_trace(PyObject *receiver)
{
    return PyException_GetTraceback(receiver);
}

PyObject *client_cause(PyObject *receiver)
{
    return PyException_GetCause(receiver);
}

PyObject *client_context(PyObject *receiver)
{
    return PyException_GetContext(receiver);
}

void client_set_args(PyObject *receiver, PyObject *value)
{
    PyException_SetArgs(receiver, value);
}

int client_set_trace(PyObject *receiver, PyObject *value)
{
    return PyException_SetTraceback(receiver, value);
}

void client_set_cause(PyObject *receiver, PyObject *value)
{
    PyException_SetCause(receiver, value);
}

void client_set_context(PyObject *receiver, PyObject *value)
{
    PyException_SetContext(receiver, value);
}

/* Transfer the getter's reference directly to the stealing setter.
   A missing context clears the cause and still sets suppress_context. */
void client_context_to_cause(PyObject *receiver)
{
    PyException_SetCause(receiver, PyException_GetContext(receiver));
}

/* Keep the getter's independent reference until the clear returns. */
void client_clear_context(PyObject *receiver)
{
    PyObject *held = PyException_GetContext(receiver);
    PyException_SetContext(receiver, NULL);
    Py_DecRef(held);
}

/* Clear without exposing or losing a pending exception. */
void client_protected_clear(PyObject *receiver)
{
    PyObject *saved = PyErr_GetRaisedException();
    client_clear_context(receiver);
    PyErr_SetRaisedException(saved);
}
