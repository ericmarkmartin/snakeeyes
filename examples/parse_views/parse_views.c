#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(char **)
// snakeeyes-variadic PyArg_ParseTuple(Py_buffer *, void **)
// snakeeyes-variadic PyArg_ParseTuple(Py_buffer *, char **, void **)

/* The y and w branches of 3.13.15 read char ** and void ** from the
   variadic list, then cast them back to Py_buffer * before access. */
int client_export(PyObject *args, const char *fmt, Py_buffer *view)
{
    return PyArg_ParseTuple(args, fmt, (char **)view);
}

int client_views(PyObject *args, const char *fmt, Py_buffer *first, Py_buffer *second)
{
    return PyArg_ParseTuple(args, fmt, first, (void **)second);
}

int client_three_views(PyObject *args, const char *fmt, Py_buffer *first,
                       Py_buffer *second, Py_buffer *third)
{
    return PyArg_ParseTuple(args, fmt, first, (char **)second, (void **)third);
}

Py_ssize_t client_export_size(PyObject *args, const char *fmt, Py_buffer *view)
{
    if (PyArg_ParseTuple(args, fmt, (char **)view)) {
        Py_ssize_t result = view->len;
        PyBuffer_Release(view);
        return result;
    }
    return -1;
}
