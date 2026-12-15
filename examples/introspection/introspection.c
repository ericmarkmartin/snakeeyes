#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_directory(PyObject *receiver)
{
    return PyObject_Dir(receiver);
}

PyObject *client_alias(PyObject *receiver, PyObject *value)
{
    return Py_GenericAlias(receiver, value);
}

const char *client_func_name(PyObject *receiver)
{
    return PyEval_GetFuncName(receiver);
}

const char *client_func_desc(PyObject *receiver)
{
    return PyEval_GetFuncDesc(receiver);
}

/* Distinguish the diagnostic suffixes without calling the receiver. */
unsigned char client_desc_first(PyObject *receiver)
{
    return *(const unsigned char *)PyEval_GetFuncDesc(receiver);
}
