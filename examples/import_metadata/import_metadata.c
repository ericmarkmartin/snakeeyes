#define Py_LIMITED_API 0x030D0000
#include <Python.h>

long client_number(void)
{
    return PyImport_GetMagicNumber();
}

const char *client_tag(void)
{
    return PyImport_GetMagicTag();
}

PyObject *client_indicator(void)
{
    PyImport_GetMagicNumber();
    return PyErr_Occurred();
}

int client_compare(const char *receiver)
{
    return PyOS_mystricmp(PyImport_GetMagicTag(), receiver);
}
