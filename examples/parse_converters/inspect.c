#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert(Py_CLEANUP_SUPPORTED == 131072, "unexpected converter flag");

typedef struct {
    PyObject *expected;
    PyObject *exception;
    int *events;
    int number;
    int code;
    int visits;
    int valid;
} probe;

int inspect_converter(PyObject *item, void *pointer)
{
    probe *p = pointer;
    int event = item ? p->number : -p->number;
    int count = p->events[0];
    if (count < 6) {
        p->events[0] = count + 1;
        p->events[count + 1] = event;
    } else {
        p->valid = 0;
    }
    p->visits++;
    if (!item) {
        if (p->visits != 2 || PyErr_Occurred() != PyExc_ValueError)
            p->valid = 0;
        return 0;  /* Cleanup's return value is ignored. */
    }
    if (p->visits != 1 || item != p->expected || PyErr_Occurred())
        p->valid = 0;
    if (p->code == 0)
        PyErr_SetObject(PyExc_ValueError, p->exception);
    return p->code;
}
