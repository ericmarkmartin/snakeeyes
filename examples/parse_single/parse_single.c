#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_Parse(int *)
// snakeeyes-variadic PyArg_Parse(PyTypeObject *, PyObject **)
// snakeeyes-variadic PyArg_Parse(int *, PyTypeObject *, PyObject **)

int client_single_truth(PyObject *args, const char *fmt, int *flag)
{
    return PyArg_Parse(args, fmt, flag);
}

int client_single_type(PyObject *args, const char *fmt, PyTypeObject *cls, PyObject **item)
{
    return PyArg_Parse(args, fmt, cls, item);
}

int client_single_pair(PyObject *args, const char *fmt, int *flag, PyTypeObject *cls,
                       PyObject **item)
{
    return PyArg_Parse(args, fmt, flag, cls, item);
}
