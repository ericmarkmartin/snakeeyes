#define Py_LIMITED_API 0x030D0000
#include <Python.h>

double client_parse(const char *input, char **end, PyObject *overflow)
{
    return PyOS_string_to_double(input, end, overflow);
}

unsigned char client_delimiter(const char *receiver)
{
    char *end;
    PyOS_string_to_double(receiver, &end, NULL);
    return *(unsigned char *)end;
}

/* These two clients require a known float. PyFloat_AsDouble then
   extracts the payload directly, without a fallible conversion. */
char *client_format(PyObject *receiver, char code, int precision, int flags, int *type)
{
    return PyOS_double_to_string(PyFloat_AsDouble(receiver), code, precision, flags, type);
}

void client_classify(PyObject *receiver, int *value)
{
    PyMem_Free(PyOS_double_to_string(PyFloat_AsDouble(receiver), (char)114, 0, 0, value));
}
