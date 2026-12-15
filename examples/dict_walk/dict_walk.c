#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_dict_next(PyObject *receiver, Py_ssize_t *pos,
                     PyObject **key, PyObject **value)
{
    return PyDict_Next(receiver, pos, key, value);
}

int client_validate_keywords(PyObject *receiver)
{
    return PyArg_ValidateKeywordArguments(receiver);
}

PyObject *client_dict_proxy(PyObject *receiver)
{
    return PyDictProxy_New(receiver);
}

/* Positions can skip deleted entries. Count successful calls. */
Py_ssize_t client_entry_count(PyObject *receiver)
{
    Py_ssize_t pos = 0L;
    Py_ssize_t count = 0L;
    while (PyDict_Next(receiver, &pos, NULL, NULL)) {
        count = count + 1L;
    }
    return count;
}

/* Promote the borrowed value before it can be invalidated. */
PyObject *client_next_value(PyObject *receiver, Py_ssize_t *pos)
{
    PyObject *value;
    if (PyDict_Next(receiver, pos, NULL, &value)) {
        return (Py_XNewRef)(value);
    }
    return NULL;
}
