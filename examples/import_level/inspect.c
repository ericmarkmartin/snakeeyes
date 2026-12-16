#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_import_indicator(const char *);

/* Record the borrowed result while the exception is still pending.
   PyDLL will propagate it as soon as this fixture returns. */
int inspect_import_indicator(const char *name, PyObject *expected, int *checked)
{
    PyObject *seen = client_import_indicator(name);
    *checked = seen == expected && seen == PyErr_Occurred();
    return seen != NULL;
}
