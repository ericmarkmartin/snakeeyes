#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_text(const char *filename, int line)
{
    return PyErr_ProgramText(filename, line);
}

void client_location(const char *filename, int line)
{
    PyErr_SyntaxLocation(filename, line);
}

void client_column(const char *filename, int line, int column)
{
    PyErr_SyntaxLocationEx(filename, line, column);
}

PyObject *client_capture(const char *receiver)
{
    PyErr_SyntaxLocation(receiver, 1);
    return PyErr_GetRaisedException();
}
