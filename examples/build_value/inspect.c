#define Py_LIMITED_API 0x030D0000
#include <Python.h>

extern PyObject *client_one(const char *, PyObject *);
extern PyObject *client_two(const char *, PyObject *, PyObject *);
extern PyObject *client_vbuild(const char *, va_list);

/* Prepare an independent reference for each transfer. */
PyObject *inspect_move(PyObject *item)
{
    return client_one("N", Py_NewRef(item));
}

PyObject *inspect_pair(PyObject *x, PyObject *y)
{
    return client_two("ON", x, Py_NewRef(y));
}

PyObject *inspect_alias(PyObject *x)
{
    return client_two("(NN)", Py_NewRef(x), Py_NewRef(x));
}

PyObject *inspect_saved(PyObject *saved)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    PyObject *value = client_one("O", NULL);
    if (value != NULL) {
        Py_DecRef(value);
        PyErr_SetString(PyExc_AssertionError, "expected failure");
        return NULL;
    }
    return PyErr_GetRaisedException();
}

static PyObject *twice(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    PyObject *a = client_vbuild(fmt, args);
    PyObject *b = a ? client_vbuild(fmt, args) : NULL;
    va_end(args);
    if (b == NULL) {
        Py_XDECREF(a);
        return NULL;
    }
    PyObject *both = PyTuple_Pack(2, a, b);
    Py_DecRef(a);
    Py_DecRef(b);
    return both;
}

PyObject *inspect_copy(PyObject *x, PyObject *y)
{
    return twice("(OO)", x, y);
}

PyObject *inspect_long_long(long long n)
{
    return twice("L", n);
}

PyObject *inspect_octet(int n)
{
    return twice("c", n);
}

PyObject *inspect_string(const char *s, Py_ssize_t n)
{
    return twice("s#", s, n);
}

/* Run a second copy with the first failure still pending. */
static PyObject *null_twice(PyObject *saved, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    if (saved != Py_None) {
        PyErr_SetRaisedException(Py_NewRef(saved));
    }
    PyObject *first = client_vbuild(fmt, args);
    int failed = first == NULL && PyErr_Occurred() != NULL;
    PyObject *second = failed ? client_vbuild(fmt, args) : NULL;
    va_end(args);
    if (!failed || second != NULL || PyErr_Occurred() == NULL) {
        Py_XDECREF(first);
        Py_XDECREF(second);
        PyErr_SetString(PyExc_AssertionError, "expected two null returns");
        return NULL;
    }
    return PyErr_GetRaisedException();
}

PyObject *inspect_null_copy(PyObject *saved, int mode)
{
    const char *fmt = mode == 0 ? "O" : mode == 1 ? " S\t:" : "N";
    return null_twice(saved, fmt, (PyObject *)NULL);
}
