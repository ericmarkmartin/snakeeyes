#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(const char *, char **)
// snakeeyes-variadic PyArg_ParseTuple(const char *, char **, Py_ssize_t *)
// snakeeyes-variadic PyArg_ParseTuple(const char *, char **, Py_ssize_t *, const char *, char **, Py_ssize_t *)

int client_encode(PyObject *args, const char *fmt, const char *encoding, char **out)
{
    return PyArg_ParseTuple(args, fmt, encoding, out);
}

int client_counted_encode(PyObject *args, const char *fmt, const char *encoding,
                          char **out, Py_ssize_t *n)
{
    return PyArg_ParseTuple(args, fmt, encoding, out, n);
}

int client_encode_pair(PyObject *args, const char *fmt,
                       const char *left, char **first, Py_ssize_t *n,
                       const char *right, char **second, Py_ssize_t *k)
{
    return PyArg_ParseTuple(args, fmt, left, first, n, right, second, k);
}

Py_ssize_t client_encoded_size(PyObject *args, const char *fmt, const char *encoding)
{
    char *data = NULL;
    Py_ssize_t n;
    if (PyArg_ParseTuple(args, fmt, encoding, &data, &n)) {
        PyMem_Free(data);
        return n;
    }
    return -1;
}

void client_clear_encoded(char **slot)
{
    PyMem_Free(*slot);
    *slot = NULL;
}
