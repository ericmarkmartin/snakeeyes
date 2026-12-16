#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyObject_CallFunctionObjArgs(PyObject *)
// snakeeyes-variadic PyObject_CallFunctionObjArgs(PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallFunctionObjArgs(PyObject *, PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallFunctionObjArgs(PyObject *, PyObject *, PyObject *, PyObject *, PyObject *, PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallMethodObjArgs(PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallMethodObjArgs(PyObject *, PyObject *, PyObject *, PyObject *, PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallFunction()
// snakeeyes-variadic PyObject_CallFunction(PyObject *)
// snakeeyes-variadic PyObject_CallFunction(PyObject *, PyObject *)
// snakeeyes-variadic PyObject_CallMethod(PyObject *)

PyObject *client_zero(PyObject *receiver)
{
    return PyObject_CallFunctionObjArgs(receiver, (PyObject *)NULL);
}

PyObject *client_one(PyObject *receiver, PyObject *value)
{
    return PyObject_CallFunctionObjArgs(receiver, value, (PyObject *)NULL);
}

PyObject *client_two(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_CallFunctionObjArgs(receiver, key, value, (PyObject *)NULL);
}

PyObject *client_method(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_CallMethodObjArgs(receiver, key, value, (PyObject *)NULL);
}

PyObject *client_empty(PyObject *receiver, const char *value)
{
    return PyObject_CallFunction(receiver, value);
}

PyObject *client_format(PyObject *receiver, const char *key, PyObject *value)
{
    return PyObject_CallFunction(receiver, key, value);
}

PyObject *client_pair(PyObject *fn, const char *fmt, PyObject *x, PyObject *y)
{
    return PyObject_CallFunction(fn, fmt, x, y);
}

PyObject *client_named(PyObject *obj, const char *name, const char *fmt, PyObject *x)
{
    return PyObject_CallMethod(obj, name, fmt, x);
}

PyObject *client_six(PyObject *receiver)
{
    return PyObject_CallFunctionObjArgs(receiver, receiver, receiver, receiver,
                                        receiver, receiver, receiver, (PyObject *)NULL);
}

PyObject *client_method_five(PyObject *receiver, PyObject *value)
{
    return PyObject_CallMethodObjArgs(receiver, value, receiver, receiver,
                                      receiver, receiver, receiver, (PyObject *)NULL);
}

PyObject *client_method_repeated(PyObject *receiver, PyObject *value)
{
    PyObject *temporary = client_method_five(receiver, value);
    if (temporary) {
        PyObject *result = client_method_five(receiver, value);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
