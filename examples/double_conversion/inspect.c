#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert('r' == 114, "repr format code");
_Static_assert(Py_DTST_FINITE == 0 && Py_DTST_INFINITE == 1 && Py_DTST_NAN == 2,
               "classifier");
_Static_assert(Py_DTSF_SIGN == 1 && Py_DTSF_ADD_DOT_0 == 2 && Py_DTSF_ALT == 4 &&
               Py_DTSF_NO_NEG_0 == 8, "conversion flags");

double client_parse(const char *, char **, PyObject *);
unsigned char client_delimiter(const char *);
char *client_format(PyObject *, char, int, int, int *);

static PyObject *take_error(void)
{
    PyObject *exc = PyErr_GetRaisedException();
    if (!exc)
        Py_RETURN_NONE;
    return exc;
}

/* Preserve the exact return value even when the exception is set. */
PyObject *inspect_parse(const char *s, int prefix, PyObject *overflow,
                        double *out, Py_ssize_t *position)
{
    char *end = NULL;
    *out = client_parse(s, prefix ? &end : NULL, overflow == Py_None ? NULL : overflow);
    *position = end ? end - s : -1;
    return take_error();
}

PyObject *inspect_delimiter(const char *s, unsigned char *byte)
{
    *byte = client_delimiter(s);
    return take_error();
}

PyObject *inspect_format(PyObject *obj, char code, int precision, int flags, int *type)
{
    char *data = client_format(obj, code, precision, flags, type);
    if (!data)
        return NULL;
    PyObject *out = PyBytes_FromString(data);
    PyMem_Free(data);
    return out;
}
