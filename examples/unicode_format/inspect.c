#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_v(const char *, va_list);

/* The same live cursor can be passed to a second Unicode conversion,
   including when the first one stopped with an exception. */
static PyObject *repeat(const char *fmt, ...)
{
    va_list cursor;
    va_start(cursor, fmt);
    PyObject *first = client_v(fmt, cursor);
    if (first == NULL) {
        first = PyErr_GetRaisedException();
    }
    PyObject *second = client_v(fmt, cursor);
    va_end(cursor);
    PyObject *results = second == NULL ? NULL : PyTuple_Pack(2, first, second);
    Py_DecRef(first);
    Py_DecRef(second);
    return results;
}

PyObject *inspect_repeat(const char *fmt, PyObject *a, PyObject *b)
{
    return repeat(fmt, a, b);
}
