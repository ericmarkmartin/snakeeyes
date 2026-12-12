#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_unicode(const char *receiver)
{
    return PyUnicode_FromString(receiver);
}

PyObject *client_intern(const char *receiver)
{
    return PyUnicode_InternFromString(receiver);
}

PyObject *client_get_attr(PyObject *receiver, const char *value)
{
    return PyObject_GetAttrString(receiver, value);
}

PyObject *client_get_item(PyObject *receiver, const char *value)
{
    return PyMapping_GetItemString(receiver, value);
}

PyObject *client_dict_get(PyObject *receiver, const char *value)
{
    return PyDict_GetItemString(receiver, value);
}

int client_has_attr(PyObject *receiver, const char *value)
{
    return PyObject_HasAttrString(receiver, value);
}

int client_has_item(PyObject *receiver, const char *value)
{
    return PyMapping_HasKeyString(receiver, value);
}

int client_check_attr(PyObject *receiver, const char *value)
{
    return PyObject_HasAttrStringWithError(receiver, value);
}

int client_check_item(PyObject *receiver, const char *value)
{
    return PyMapping_HasKeyStringWithError(receiver, value);
}

int client_del_attr(PyObject *receiver, const char *value)
{
    return PyObject_DelAttrString(receiver, value);
}

int client_del_item(PyObject *receiver, const char *value)
{
    return PyObject_DelItemString(receiver, value);
}

int client_del_dict(PyObject *receiver, const char *value)
{
    return PyDict_DelItemString(receiver, value);
}

int client_optional_attr(PyObject *receiver, const char *key, PyObject **value)
{
    return PyObject_GetOptionalAttrString(receiver, key, value);
}

int client_optional_item(PyObject *receiver, const char *key, PyObject **value)
{
    return PyMapping_GetOptionalItemString(receiver, key, value);
}

int client_dict_ref(PyObject *receiver, const char *key, PyObject **value)
{
    return PyDict_GetItemStringRef(receiver, key, value);
}

int client_set_attr(PyObject *receiver, const char *key, PyObject *value)
{
    return PyObject_SetAttrString(receiver, key, value);
}

int client_set_item(PyObject *receiver, const char *key, PyObject *value)
{
    return PyMapping_SetItemString(receiver, key, value);
}

int client_set_dict(PyObject *receiver, const char *key, PyObject *value)
{
    return PyDict_SetItemString(receiver, key, value);
}
