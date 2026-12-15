#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_dict_keys(PyObject *receiver)
{
    return PyDict_Keys(receiver);
}

PyObject *client_dict_values(PyObject *receiver)
{
    return PyDict_Values(receiver);
}

PyObject *client_dict_items(PyObject *receiver)
{
    return PyDict_Items(receiver);
}

PyObject *client_mapping_keys(PyObject *receiver)
{
    return PyMapping_Keys(receiver);
}

PyObject *client_mapping_values(PyObject *receiver)
{
    return PyMapping_Values(receiver);
}

PyObject *client_mapping_items(PyObject *receiver)
{
    return PyMapping_Items(receiver);
}

PyObject *client_dict_copy(PyObject *receiver)
{
    return PyDict_Copy(receiver);
}

PyObject *client_sequence_tuple(PyObject *receiver)
{
    return PySequence_Tuple(receiver);
}

PyObject *client_sequence_list(PyObject *receiver)
{
    return PySequence_List(receiver);
}

PyObject *client_list_tuple(PyObject *receiver)
{
    return PyList_AsTuple(receiver);
}

PyObject *client_set_new(PyObject *receiver)
{
    return PySet_New(receiver);
}

PyObject *client_frozen_new(PyObject *receiver)
{
    return PyFrozenSet_New(receiver);
}

PyObject *client_dict_new(void)
{
    return PyDict_New();
}

void client_dict_clear(PyObject *receiver)
{
    PyDict_Clear(receiver);
}

PyObject *client_clear_keys(PyObject *receiver)
{
    PyDict_Clear(receiver);
    return PyMapping_Keys(receiver);
}


Py_ssize_t client_set_new_size(PyObject *receiver)
{
    PyObject *temporary = PySet_New(receiver);
    if (temporary) {
        Py_ssize_t size = PySet_Size(temporary);
        Py_DecRef(temporary);
        return size;
    }
    return -1;
}

Py_ssize_t client_frozen_new_size(PyObject *receiver)
{
    PyObject *temporary = PyFrozenSet_New(receiver);
    if (temporary) {
        Py_ssize_t size = PySet_Size(temporary);
        Py_DecRef(temporary);
        return size;
    }
    return -1;
}


int client_set_new_contains(PyObject *receiver, PyObject *value)
{
    PyObject *temporary = PySet_New(receiver);
    if (temporary) {
        int result = PySet_Contains(temporary, value);
        Py_DecRef(temporary);
        return result;
    }
    return -1;
}

int client_frozen_new_contains(PyObject *receiver, PyObject *value)
{
    PyObject *temporary = PyFrozenSet_New(receiver);
    if (temporary) {
        int result = PySet_Contains(temporary, value);
        Py_DecRef(temporary);
        return result;
    }
    return -1;
}

PyObject *client_remaining_list(PyObject *receiver)
{
    PyObject *temporary = PySequence_Tuple(receiver);
    if (temporary) {
        PyObject *result = PySequence_List(receiver);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}

PyObject *client_snapshot_at(PyObject *receiver, Py_ssize_t index)
{
    PyObject *temporary = PySequence_List(receiver);
    if (temporary) {
        PyObject *result = PyList_GetItemRef(temporary, index);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
