/* Observe GetIndices' return code even with a pending OverflowError. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_get(PyObject *, Py_ssize_t, Py_ssize_t *, Py_ssize_t *, Py_ssize_t *);

int test_overflow(PyObject *s, Py_ssize_t length, Py_ssize_t *start,
                  Py_ssize_t *stop, Py_ssize_t *step)
{
    int result = client_get(s, length, start, stop, step);
    if (!PyErr_Occurred())
        return 2;
    if (PyErr_ExceptionMatches(PyExc_OverflowError))
        PyErr_Clear();
    return result;
}
