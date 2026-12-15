#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(converter, void *)
// snakeeyes-variadic PyArg_ParseTuple(converter, void *, converter, void *)
// snakeeyes-variadic PyArg_ParseTuple(converter, void *, converter, void *, converter, void *)

typedef int (*converter)(PyObject *, void *);

int client_convert(PyObject *args, const char *fmt, converter convert, void *out)
{
    return PyArg_ParseTuple(args, fmt, convert, out);
}

int client_convert_pair(PyObject *args, const char *fmt, converter first, void *p,
                        converter second, void *q)
{
    return PyArg_ParseTuple(args, fmt, first, p, second, q);
}

int client_convert_triple(PyObject *args, const char *fmt, converter first, void *p,
                          converter second, void *q, converter third, void *r)
{
    return PyArg_ParseTuple(args, fmt, first, p, second, q, third, r);
}
