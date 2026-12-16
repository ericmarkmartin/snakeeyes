#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_list(PyObject *, const char *, va_list);
PyObject *client_capture(PyObject *, const char *, PyObject *);

/* Take each pending exception before reusing the original cursor. */
static PyObject *repeat(PyObject *cls, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    client_list(cls, fmt, args);
    PyObject *first = PyErr_GetRaisedException();
    client_list(cls, fmt, args);
    PyObject *second = PyErr_GetRaisedException();
    va_end(args);
    PyObject *pair = first && second ? PyTuple_Pack(2, first, second) : NULL;
    Py_DecRef(first);
    Py_DecRef(second);
    return pair;
}

PyObject *inspect_repeat(PyObject *cls, const char *fmt, PyObject *item, Py_ssize_t index)
{
    return repeat(cls, fmt, item, item, index);
}

PyObject *inspect_replace(PyObject *old_cls, PyObject *cls, const char *fmt, PyObject *item)
{
    PyObject *old = PyObject_CallNoArgs(old_cls);
    if (!old)
        return NULL;
    PyErr_SetRaisedException(old);
    return client_capture(cls, fmt, item);
}
