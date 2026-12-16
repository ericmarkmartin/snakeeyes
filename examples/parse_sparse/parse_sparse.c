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

/* For s*|O$p the first export is mandatory. The caller supplies an
   initialized flag in case the optional predicate is absent. */
int client_sparse_consume(PyObject *args, PyObject *kwargs, const char *fmt,
                          char *const *names, Py_buffer *view,
                          PyObject **middle, int *flag)
{
    if (PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, view, middle, flag)) {
        int saved = *flag;
        PyBuffer_Release(view);
        return saved;
    }
    return -1;
}

/* An omitted predicate may leave any int, including -1. Check the
   indicator, then publish the snapshot back to the original cell. */
int client_sparse_checked(PyObject *args, PyObject *kwargs, const char *fmt,
                          char *const *names, Py_buffer *view,
                          PyObject **middle, int *flag)
{
    int saved = client_sparse_consume(args, kwargs, fmt, names, view, middle, flag);
    if (PyErr_Occurred())
        return 0;
    *flag = saved;
    return 1;
}
