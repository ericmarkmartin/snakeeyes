#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef void (*writer)(const char *, const char *);

PyObject *inspect_pending(writer write, const char *format, const char *value, PyObject *saved)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    write(format, value);
    return PyErr_GetRaisedException();
}
