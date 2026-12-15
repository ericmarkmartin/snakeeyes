#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_ssize_t client_nargs(size_t nargsf)
{
    return PyVectorcall_NARGS(nargsf);
}

PyObject *client_direct(PyObject *target, PyObject *const *array, size_t nargsf, PyObject *names)
{
    return PyObject_Vectorcall(target, array, nargsf, names);
}

PyObject *client_method(PyObject *target, PyObject *const *array, size_t nargsf, PyObject *names)
{
    return PyObject_VectorcallMethod(target, array, nargsf, names);
}

PyObject *client_packed(PyObject *receiver, PyObject *args, PyObject *keywords)
{
    return PyVectorcall_Call(receiver, args, keywords);
}

PyObject *client_one(PyObject *receiver, PyObject *value)
{
    return PyObject_Vectorcall(receiver, &value, 1, NULL);
}

PyObject *client_method_zero(PyObject *receiver, PyObject *value)
{
    return PyObject_VectorcallMethod(receiver, &value, 1 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL);
}
