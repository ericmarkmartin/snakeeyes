#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_print(void);
void client_print_ex(int);
void client_unraisable(PyObject *);
PyObject *client_confirm(PyObject *);

static void pending(PyObject *exc)
{
    Py_IncRef(exc);
    PyErr_SetRaisedException(exc);
}

void inspect_print(PyObject *exc)
{
    pending(exc);
    client_print();
}

void inspect_print_ex(PyObject *exc, int flag)
{
    pending(exc);
    client_print_ex(flag);
}

void inspect_unraisable(PyObject *exc, PyObject *subject)
{
    pending(exc);
    client_unraisable(subject);
}

int inspect_confirm(PyObject *exc, PyObject *subject)
{
    pending(exc);
    PyObject *secondary = client_confirm(subject);
    if (secondary) {
        Py_DecRef(secondary);
        return 0;
    }
    return 1;
}
