#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_unicode_v(const char *, va_list);
PyObject *client_bytes_v(const char *, va_list);

static PyObject *supply(int as_bytes, const char *format, ...)
{
    va_list args;
    va_start(args, format);
    PyObject *result;
    if (as_bytes) {
        result = client_bytes_v(format, args);
    } else {
        result = client_unicode_v(format, args);
        /* The pinned Unicode implementation traverses a copy. */
        if (result != NULL) {
            PyObject *again = client_unicode_v(format, args);
            PyObject *pair = again == NULL ? NULL : PyTuple_Pack(2, result, again);
            Py_DecRef(again);
            Py_DecRef(result);
            result = pair;
        }
    }
    va_end(args);
    return result;
}

PyObject *inspect_list(int as_bytes, const char *format, const char *value)
{
    return supply(as_bytes, format, value);
}
