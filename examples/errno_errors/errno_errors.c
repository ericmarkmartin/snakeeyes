#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_plain(PyObject *receiver)
{
    return PyErr_SetFromErrno(receiver);
}

PyObject *client_filename(PyObject *receiver, const char *value)
{
    return PyErr_SetFromErrnoWithFilename(receiver, value);
}

PyObject *client_path(PyObject *receiver, PyObject *value)
{
    return PyErr_SetFromErrnoWithFilenameObject(receiver, value);
}

PyObject *client_pair(PyObject *cls, PyObject *first, PyObject *second)
{
    return PyErr_SetFromErrnoWithFilenameObjects(cls, first, second);
}

/* Report errno after conversion. The proof specializes to inputs
   whose conversion overflows, independent of the old errno. */
PyObject *client_conversion_error(const char *receiver, PyObject *value)
{
    PyOS_strtol(receiver, NULL, 10);
    PyErr_SetFromErrno(value);
    return PyErr_GetRaisedException();
}
