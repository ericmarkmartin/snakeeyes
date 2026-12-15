#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(const char **)
// snakeeyes-variadic PyArg_ParseTuple(const char **, Py_ssize_t *)
// snakeeyes-variadic PyArg_ParseTuple(const char **, Py_ssize_t *, const char **)

int client_text(PyObject *args, const char *fmt, const char **out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_counted_text(PyObject *args, const char *fmt, const char **out, Py_ssize_t *size)
{
    return PyArg_ParseTuple(args, fmt, out, size);
}

int client_text_pair(PyObject *args, const char *fmt, const char **first,
                     Py_ssize_t *size, const char **second)
{
    return PyArg_ParseTuple(args, fmt, first, size, second);
}

Py_ssize_t client_text_size(PyObject *args, const char *fmt, const char **out)
{
    Py_ssize_t size;
    if (PyArg_ParseTuple(args, fmt, out, &size))
        return size;
    return -1;
}
