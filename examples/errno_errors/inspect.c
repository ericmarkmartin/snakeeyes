#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <errno.h>

PyObject *client_plain(PyObject *receiver);

/* Queue the pending callback and test EINTR without executing Python
   bytecode between the setup and the call under test. */
PyObject *inspect_interrupted(PyObject *cls)
{
    PyErr_SetInterrupt();
    errno = EINTR;
    return client_plain(cls);
}
