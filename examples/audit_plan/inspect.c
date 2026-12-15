#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*builder)(void *);

int client_convert(const char *, const char *, builder, void *);
int client_pair(const char *, const char *, builder, void *, builder, void *);

struct context {
    PyObject *callback;
    int calls;
    int pending;
};

static PyObject *convert(void *raw)
{
    struct context *ctx = raw;
    ctx->calls++;
    if (PyErr_Occurred()) {
        ctx->pending++;
        return NULL;
    }
    return PyObject_CallNoArgs(ctx->callback);
}

/* Observe both parts of the result before the ctypes boundary can
   interpret a restored exception as an exception of the test itself. */
PyObject *inspect_event(const char *name, const char *fmt, PyObject *saved,
                        PyObject *first, PyObject *second)
{
    struct context a = {first, 0, 0};
    struct context b = {second, 0, 0};
    if (saved != Py_None) {
        PyErr_SetRaisedException(Py_NewRef(saved));
    }
    int status = second == Py_None
        ? client_convert(name, fmt, convert, &a)
        : client_pair(name, fmt, convert, &a, convert, &b);
    PyObject *exception = PyErr_GetRaisedException();
    if (exception == NULL) {
        exception = Py_NewRef(Py_None);
    }
    return Py_BuildValue("iNiii", status, exception, a.calls, b.calls, a.pending + b.pending);
}
