#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_noargs(PyObject *receiver)
{
    return PyObject_CallNoArgs(receiver);
}

PyObject *client_args(PyObject *receiver, PyObject *value)
{
    return PyObject_CallObject(receiver, value);
}

PyObject *client_kwargs(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_Call(receiver, key, value);
}

PyObject *client_type(PyObject *receiver)
{
    return PyObject_Type(receiver);
}

int client_instance(PyObject *receiver, PyObject *value)
{
    return PyObject_IsInstance(receiver, value);
}

int client_subclass(PyObject *receiver, PyObject *value)
{
    return PyObject_IsSubclass(receiver, value);
}

int client_subtype(PyTypeObject *receiver, PyTypeObject *value)
{
    return PyType_IsSubtype(receiver, value);
}

unsigned long client_type_flags(PyTypeObject *receiver)
{
    return PyType_GetFlags(receiver);
}

PyObject *client_type_name(PyTypeObject *receiver)
{
    return PyType_GetName(receiver);
}

PyObject *client_type_qualname(PyTypeObject *receiver)
{
    return PyType_GetQualName(receiver);
}

PyObject *client_type_fullname(PyTypeObject *receiver)
{
    return PyType_GetFullyQualifiedName(receiver);
}

PyObject *client_type_module(PyTypeObject *receiver)
{
    return PyType_GetModuleName(receiver);
}

PyObject *client_compare(PyObject *x, PyObject *y, int op)
{
    return PyObject_RichCompare(x, y, op);
}

int client_compare_bool(PyObject *x, PyObject *y, int op)
{
    return PyObject_RichCompareBool(x, y, op);
}

PyObject *client_compare_text(PyObject *x, PyObject *y, int op)
{
    return PyUnicode_RichCompare(x, y, op);
}

/* Run a callback for its side effects. Drop any returned object and
   expose the borrowed exception type to the caller. */
PyObject *client_invoke_error(PyObject *receiver)
{
    Py_DecRef(PyObject_CallNoArgs(receiver));
    return PyErr_Occurred();
}
