#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_contains(PyObject *receiver, PyObject *value)
{
    return PySequence_Contains(receiver, value);
}

int client_in(PyObject *receiver, PyObject *value)
{
    return PySequence_In(receiver, value);
}

Py_ssize_t client_count(PyObject *receiver, PyObject *value)
{
    return PySequence_Count(receiver, value);
}

Py_ssize_t client_index(PyObject *receiver, PyObject *value)
{
    return PySequence_Index(receiver, value);
}

/* Count in the state left by the successful membership check. */
Py_ssize_t client_count_if_present(PyObject *receiver, PyObject *value)
{
    int present = PySequence_Contains(receiver, value);
    if (present < 1) {
        return present;
    }
    return PySequence_Count(receiver, value);
}
