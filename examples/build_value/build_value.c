#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic Py_BuildValue()
// snakeeyes-variadic Py_BuildValue(PyObject *)
// snakeeyes-variadic Py_BuildValue(PyObject *, PyObject *)

PyObject *client_empty(const char *receiver)
{
    return Py_BuildValue(receiver);
}

PyObject *client_one(const char *receiver, PyObject *value)
{
    return Py_BuildValue(receiver, value);
}

PyObject *client_two(const char *receiver, PyObject *key, PyObject *value)
{
    return Py_BuildValue(receiver, key, value);
}

PyObject *client_vbuild(const char *receiver, va_list values)
{
    return Py_VaBuildValue(receiver, values);
}
