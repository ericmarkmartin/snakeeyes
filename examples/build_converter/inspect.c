#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*builder)(void *);
extern PyObject *client_convert(const char *, builder, void *);
extern PyObject *client_copy(const char *, va_list);

struct context {
    int calls;
    int fail;
    PyObject *item;
};

static PyObject *step(void *data)
{
    struct context *state = data;
    if (++state->calls == state->fail) {
        PyErr_SetObject(PyExc_LookupError, state->item);
        return NULL;
    }
    return Py_NewRef(state->item);
}

static PyObject *twice(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    PyObject *a = client_copy(fmt, args);
    PyObject *b = a ? client_copy(fmt, args) : NULL;
    va_end(args);
    if (!b) {
        Py_XDECREF(a);
        return NULL;
    }
    PyObject *both = PyTuple_Pack(2, a, b);
    Py_DecRef(a);
    Py_DecRef(b);
    return both;
}

PyObject *inspect_convert(const char *fmt, PyObject *item, int copy, int fail, int *calls)
{
    struct context state = {0, fail, item};
    PyObject *out = copy ? twice(fmt, step, (void *)&state)
                         : client_convert(fmt, step, &state);
    *calls = state.calls;
    return out;
}
