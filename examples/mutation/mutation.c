#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_attr_set(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_SetAttr(receiver, key, value);
}

int client_item_set(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_SetItem(receiver, key, value);
}

int client_dict_set(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyDict_SetItem(receiver, key, value);
}

int client_attr_delete(PyObject *receiver, PyObject *value)
{
    return PyObject_DelAttr(receiver, value);
}

int client_item_delete(PyObject *receiver, PyObject *value)
{
    return PyObject_DelItem(receiver, value);
}

int client_dict_delete(PyObject *receiver, PyObject *value)
{
    return PyDict_DelItem(receiver, value);
}

int client_list_append(PyObject *receiver, PyObject *value)
{
    return PyList_Append(receiver, value);
}

int client_list_reverse(PyObject *receiver)
{
    return PyList_Reverse(receiver);
}

int client_append_reverse(PyObject *receiver, PyObject *value)
{
    if (PyList_Append(receiver, value))
        return -1;
    return PyList_Reverse(receiver);
}

int client_list_sort(PyObject *receiver)
{
    return PyList_Sort(receiver);
}

int client_set_add(PyObject *receiver, PyObject *value)
{
    return PySet_Add(receiver, value);
}

int client_set_discard(PyObject *receiver, PyObject *value)
{
    return PySet_Discard(receiver, value);
}

int client_set_contains(PyObject *receiver, PyObject *value)
{
    return PySet_Contains(receiver, value);
}

int client_dict_contains(PyObject *receiver, PyObject *value)
{
    return PyDict_Contains(receiver, value);
}

int client_set_clear(PyObject *receiver)
{
    return PySet_Clear(receiver);
}

PyObject *client_set_pop(PyObject *receiver)
{
    return PySet_Pop(receiver);
}

PyObject *client_set_clear_pop(PyObject *receiver)
{
    PySet_Clear(receiver);
    return PySet_Pop(receiver);
}

int client_dict_put_remove(PyObject *receiver, PyObject *key, PyObject *value)
{
    if (PyDict_SetItem(receiver, key, value))
        return -1;
    return PyDict_DelItem(receiver, key);
}

int client_set_add_contains(PyObject *receiver, PyObject *value)
{
    if (PySet_Add(receiver, value))
        return -1;
    return PySet_Contains(receiver, value);
}


Py_ssize_t client_set_add_size(PyObject *receiver, PyObject *value)
{
    if (PySet_Add(receiver, value) < 0)
        return -1;
    return PySet_Size(receiver);
}

Py_ssize_t client_set_discard_size(PyObject *receiver, PyObject *value)
{
    if (PySet_Discard(receiver, value) < 0)
        return -1;
    return PySet_Size(receiver);
}
