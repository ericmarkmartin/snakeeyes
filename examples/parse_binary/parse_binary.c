#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(char **)
// snakeeyes-variadic PyArg_ParseTuple(char **, Py_ssize_t *)

/* Match the va_arg type in the pinned y branch. The returned bytes
   are borrowed. These wrappers never write through *out. */
int client_binary(PyObject *args, const char *fmt, char **out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_counted_binary(PyObject *args, const char *fmt, char **out, Py_ssize_t *size)
{
    return PyArg_ParseTuple(args, fmt, out, size);
}
