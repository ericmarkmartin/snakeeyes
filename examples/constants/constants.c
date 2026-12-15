#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_constant(unsigned int value)
{
    return Py_GetConstant(value);
}

PyObject *client_constant_borrowed(unsigned int value)
{
    return Py_GetConstantBorrowed(value);
}

/* Use the exported functions to exercise their ABI contracts directly. */
int client_is(PyObject *receiver, PyObject *value)
{
    return (Py_Is)(receiver, value);
}

int client_is_none(PyObject *receiver)
{
    return (Py_IsNone)(receiver);
}

int client_is_true(PyObject *receiver)
{
    return (Py_IsTrue)(receiver);
}

int client_is_false(PyObject *receiver)
{
    return (Py_IsFalse)(receiver);
}

/* The caller supplies a valid constant identifier. */
int client_constant_true(unsigned int value)
{
    return (Py_IsTrue)(Py_GetConstantBorrowed(value));
}

PyObject *client_promote_constant(unsigned int value)
{
    return (Py_XNewRef)(Py_GetConstantBorrowed(value));
}
