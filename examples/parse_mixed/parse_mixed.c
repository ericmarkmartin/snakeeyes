#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(Py_buffer *, int *)
// snakeeyes-variadic PyArg_ParseTuple(PyTypeObject *, PyObject **, Py_buffer *, int *)
// snakeeyes-variadic PyArg_ParseTuple(const char *, char **, Py_ssize_t *, Py_buffer *, int *)

int client_view_predicate(PyObject *args, const char *fmt, Py_buffer *view, int *test)
{
    return PyArg_ParseTuple(args, fmt, view, test);
}

int client_pinned_truth(PyObject *args, const char *fmt, Py_buffer *view)
{
    int result;
    if (PyArg_ParseTuple(args, fmt, view, &result)) {
        PyBuffer_Release(view);
        return result;
    }
    return -1;
}

int client_checked_view(PyObject *args, const char *fmt, PyTypeObject *cls,
                        PyObject **item, Py_buffer *view, int *test)
{
    return PyArg_ParseTuple(args, fmt, cls, item, view, test);
}

int client_encoded_view(PyObject *args, const char *fmt,
                        const char *encoding, char **copy, Py_ssize_t *n,
                        Py_buffer *view, int *test)
{
    return PyArg_ParseTuple(args, fmt, encoding, copy, n, view, test);
}
