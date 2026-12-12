#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_attr(PyObject *receiver, PyObject *value)
{
    return PyObject_GetAttr(receiver, value);
}

PyObject *client_item(PyObject *receiver, PyObject *value)
{
    return PyObject_GetItem(receiver, value);
}

int client_has_attr(PyObject *receiver, PyObject *value)
{
    return PyObject_HasAttr(receiver, value);
}

int client_has_item(PyObject *receiver, PyObject *value)
{
    return PyMapping_HasKey(receiver, value);
}

int client_has_attr_checked(PyObject *receiver, PyObject *value)
{
    return PyObject_HasAttrWithError(receiver, value);
}

int client_has_item_checked(PyObject *receiver, PyObject *value)
{
    return PyMapping_HasKeyWithError(receiver, value);
}

PyObject *client_optional_attr(PyObject *receiver, PyObject *value)
{
    PyObject *result;
    PyObject_GetOptionalAttr(receiver, value, &result);
    return result;
}

PyObject *client_optional_item(PyObject *receiver, PyObject *value)
{
    PyObject *result;
    PyMapping_GetOptionalItem(receiver, value, &result);
    return result;
}
