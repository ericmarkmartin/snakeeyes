#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_enable(void)
{
    return PyGC_Enable();
}

int client_disable(void)
{
    return PyGC_Disable();
}

int client_enabled(void)
{
    return PyGC_IsEnabled();
}

Py_ssize_t client_collect(void)
{
    return PyGC_Collect();
}

int client_tracked(PyObject *receiver)
{
    return PyObject_GC_IsTracked(receiver);
}

int client_finalized(PyObject *receiver)
{
    return PyObject_GC_IsFinalized(receiver);
}

void client_track(PyObject *receiver)
{
    PyObject_GC_Track(receiver);
}

void client_untrack(PyObject *receiver)
{
    PyObject_GC_UnTrack(receiver);
}

void client_gc_del(PyObject *receiver)
{
    PyObject_GC_Del(receiver);
}

/* Restore the caller's setting on both paths. No collection callbacks
   can run between disabling and restoring it. */
int client_paused_collect(void)
{
    if (PyGC_Disable()) {
        PyGC_Collect();
        PyGC_Enable();
    }
    else {
        PyGC_Collect();
    }
    return PyGC_IsEnabled();
}

/* On the two-pass path the incoming indicator owns a live exception.
   Take that strong reference while its context is cleared. Setting it
   back transfers ownership before collecting again. With no pending
   exception the first pass still runs and we report -1. */
Py_ssize_t client_collect_clear_pending(void)
{
    PyGC_Collect();
    PyObject *error = PyErr_GetRaisedException();
    if (error) {
        PyException_SetContext(error, NULL);
        PyErr_SetRaisedException(error);
        return PyGC_Collect();
    }
    return -1;
}
