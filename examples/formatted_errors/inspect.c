#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_format_v(PyObject *, const char *, va_list);
PyObject *client_capture(PyObject *, const char *, const char *);
PyObject *client_warning_error(const char *, const char *);

static PyObject *supply(PyObject *cls, const char *format, ...)
{
    va_list args;
    va_start(args, format);
    PyObject *out = client_format_v(cls, format, args);
    va_end(args);
    return out;
}

PyObject *inspect_list(PyObject *cls, const char *format, const char *value)
{
    return supply(cls, format, value);
}

/* Give the indicator the only strong reference to the old instance. */
PyObject *inspect_replace(PyObject *previous, PyObject *cls, const char *format, const char *value)
{
    PyObject *old = PyObject_CallNoArgs(previous);
    if (old == NULL)
        return NULL;
    PyErr_SetRaisedException(old);
    return client_capture(cls, format, value);
}

PyObject *inspect_warning(const char *format, const char *value)
{
    PyObject *out = client_warning_error(format, value);
    if (out == NULL && !PyErr_Occurred())
        Py_RETURN_NONE;
    return out;
}
