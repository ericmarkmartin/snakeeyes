#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_create(const char *name, PyObject *base, PyObject *dict)
{
    return PyErr_NewException(name, base, dict);
}

PyObject *client_document(const char *name, const char *doc,
                          PyObject *base, PyObject *dict)
{
    return PyErr_NewExceptionWithDoc(name, doc, base, dict);
}

PyObject *client_import(PyObject *msg, PyObject *name, PyObject *path)
{
    return PyErr_SetImportError(msg, name, path);
}

PyObject *client_subclass(PyObject *cls, PyObject *msg, PyObject *name, PyObject *path)
{
    return PyErr_SetImportErrorSubclass(cls, msg, name, path);
}

PyObject *client_capture(PyObject *receiver)
{
    PyErr_SetImportError(receiver, NULL, NULL);
    return PyErr_GetRaisedException();
}
