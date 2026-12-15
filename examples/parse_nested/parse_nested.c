#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_Parse(int *, int *)
// snakeeyes-variadic PyArg_ParseTuple(int *, int *)

int client_group(PyObject *args, const char *fmt, int *left, int *right)
{
    return PyArg_Parse(args, fmt, left, right);
}

int client_tuple_group(PyObject *args, const char *fmt, int *left, int *right)
{
    return PyArg_ParseTuple(args, fmt, left, right);
}
