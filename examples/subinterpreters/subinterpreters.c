#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyThreadState *client_new(void)
{
    return Py_NewInterpreter();
}

void client_end(PyThreadState *receiver)
{
    Py_EndInterpreter(receiver);
}

/* Pinned legacy constructor profile. On normal return child is a
   fresh current state with no active frame. */
PyThreadState *client_roundtrip(void)
{
    PyThreadState *parent = PyThreadState_Get();
    PyThreadState *child = Py_NewInterpreter();
    Py_EndInterpreter(child);
    PyEval_RestoreThread(parent);
    return PyThreadState_Get();
}
