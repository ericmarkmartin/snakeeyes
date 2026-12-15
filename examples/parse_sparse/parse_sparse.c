#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTupleAndKeywords(Py_buffer *, PyObject **, int *)
// snakeeyes-variadic PyArg_ParseTupleAndKeywords(Py_buffer *, PyTypeObject *, PyObject **, int *)

int client_sparse(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                  Py_buffer *view, PyObject **middle, int *flag)
{
    return PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, view, middle, flag);
}

int client_sparse_type(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                       Py_buffer *view, PyTypeObject *cls, PyObject **middle, int *flag)
{
    return PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, view, cls, middle, flag);
}

int client_sparse_v(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                    va_list cursor)
{
    return PyArg_VaParseTupleAndKeywords(args, kwargs, fmt, names, cursor);
}
