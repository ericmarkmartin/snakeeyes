#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(int *, char **)
// snakeeyes-variadic PyArg_ParseTuple(int *, char **, Py_ssize_t *)

/* The borrowed output is read-only even though y retrieves char **. */
int client_predicate_bytes(PyObject *args, const char *fmt, int *test, char **out)
{
    return PyArg_ParseTuple(args, fmt, test, out);
}

int client_predicate_counted(PyObject *args, const char *fmt, int *test,
                             char **out, Py_ssize_t *n)
{
    return PyArg_ParseTuple(args, fmt, test, out, n);
}

int client_truth_and_bytes(PyObject *args, const char *fmt, char **out)
{
    int test;
    if (PyArg_ParseTuple(args, fmt, &test, out))
        return test;
    return -1;
}
