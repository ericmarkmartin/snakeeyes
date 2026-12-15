#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_concat(PyObject *receiver, PyObject *value)
{
    return PySequence_Concat(receiver, value);
}

PyObject *client_iconcat(PyObject *receiver, PyObject *value)
{
    return PySequence_InPlaceConcat(receiver, value);
}

PyObject *client_repeat(PyObject *receiver, Py_ssize_t index)
{
    return PySequence_Repeat(receiver, index);
}

PyObject *client_irepeat(PyObject *receiver, Py_ssize_t index)
{
    return PySequence_InPlaceRepeat(receiver, index);
}

PyObject *client_fast(PyObject *receiver, const char *value)
{
    return PySequence_Fast(receiver, value);
}

PyObject *client_list_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop)
{
    return PyList_GetSlice(obj, start, stop);
}

PyObject *client_tuple_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop)
{
    return PyTuple_GetSlice(obj, start, stop);
}

PyObject *client_sequence_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop)
{
    return PySequence_GetSlice(obj, start, stop);
}

int client_delete_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop)
{
    return PySequence_DelSlice(obj, start, stop);
}

int client_set_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop, PyObject *value)
{
    return PySequence_SetSlice(obj, start, stop, value);
}

int client_list_set_slice(PyObject *obj, Py_ssize_t start, Py_ssize_t stop, PyObject *value)
{
    return PyList_SetSlice(obj, start, stop, value);
}

PyObject *client_slice_new(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PySlice_New(receiver, key, value);
}


PyObject *client_fast_twice(PyObject *receiver, const char *value)
{
    PyObject *temporary = PySequence_Fast(receiver, value);
    if (temporary) {
        PyObject *result = PySequence_Fast(temporary, value);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
