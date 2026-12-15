#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_strict(PyObject *receiver)
{
    return PyCodec_StrictErrors(receiver);
}

PyObject *client_ignore(PyObject *receiver)
{
    return PyCodec_IgnoreErrors(receiver);
}

PyObject *client_replace(PyObject *receiver)
{
    return PyCodec_ReplaceErrors(receiver);
}

PyObject *client_xml(PyObject *receiver)
{
    return PyCodec_XMLCharRefReplaceErrors(receiver);
}

PyObject *client_backslash(PyObject *receiver)
{
    return PyCodec_BackslashReplaceErrors(receiver);
}

PyObject *client_name(PyObject *receiver)
{
    return PyCodec_NameReplaceErrors(receiver);
}

/* For a decode error the setter succeeds and stores the raw index.
   The handler then reads the clipped end through the getter. */
PyObject *client_ignore_through(PyObject *receiver, Py_ssize_t index)
{
    PyUnicodeDecodeError_SetEnd(receiver, index);
    return PyCodec_IgnoreErrors(receiver);
}
