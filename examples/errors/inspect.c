#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_matches(PyObject *);
int client_set_matches(PyObject *, PyObject *);
int client_bad_argument(void);
PyObject *client_no_memory(void);

/* Extract the pending error before ctypes raises it. */
PyObject *inspect_set_matches(PyObject *cls, PyObject *target, int *first, int *second)
{
    *first = client_set_matches(cls, target);
    *second = client_matches(target);
    return PyErr_GetRaisedException();
}

PyObject *inspect_builtin(int memory, int *sentinel)
{
    *sentinel = memory ? client_no_memory() == NULL : client_bad_argument() == 0;
    return PyErr_GetRaisedException();
}
