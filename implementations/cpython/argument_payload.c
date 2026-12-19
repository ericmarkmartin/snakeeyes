#include <Python.h>

/* CPython-only test type. The driver breaks the initial owner cycle
   before any last release. No arbitrary Python code may keep a cycle
   through this untracked payload. */
typedef struct ArgumentPayload {
    PyObject_HEAD
    PyObject *owner;
    PyObject *target;
    PyObject *spare;
} ArgumentPayload;

extern void client_replace_args(PyObject *receiver, PyObject *value);

void argument_payload_finalize(PyObject *self)
{
    client_replace_args(((ArgumentPayload *)self)->owner,
                        ((ArgumentPayload *)self)->spare);
}

void argument_payload_dealloc(PyObject *self)
{
    if (PyObject_CallFinalizerFromDealloc(self) < 0) {
        return;
    }
    Py_DecRef(((ArgumentPayload *)self)->owner);
    Py_DecRef(((ArgumentPayload *)self)->target);
    Py_DecRef(((ArgumentPayload *)self)->spare);
    PyObject_Free(self);
}
