#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*builder)(void *);
extern PyObject *client_objects(const char *, PyObject *, PyObject *);
extern PyObject *client_callbacks(const char *, builder, void *, builder, void *,
                                  builder, void *, builder, void *);
extern PyObject *client_vgroup(const char *, va_list);

PyObject *inspect_moves(PyObject *x)
{
    return client_objects("[NN]", Py_NewRef(x), Py_NewRef(x));
}

static PyObject *twice(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    PyObject *a = client_vgroup(fmt, args);
    PyObject *b = a ? client_vgroup(fmt, args) : NULL;
    va_end(args);
    if (!b) {
        Py_XDECREF(a);
        return NULL;
    }
    PyObject *result = PyTuple_Pack(2, a, b);
    Py_DecRef(a);
    Py_DecRef(b);
    return result;
}

PyObject *inspect_mixed(PyObject *item, int n, const char *data, Py_ssize_t size)
{
    return twice("{O[is#]}", item, n, data, size);
}

struct event {
    int *log;
    int *position;
    int id;
    PyObject *error;
    PyObject *key;
};

/* The only outputs containing these capsules are consumed before the
   event array leaves scope. No observer returns a capsule to Python. */
static void retire(PyObject *capsule)
{
    struct event *p = PyCapsule_GetPointer(capsule, NULL);
    if (p)
        p->log[(*p->position)++] = -p->id;
}

static PyObject *step(void *data)
{
    struct event *p = data;
    p->log[(*p->position)++] = p->id + (PyErr_Occurred() ? 100 : 0);
    if (p->error) {
        PyErr_SetRaisedException(Py_NewRef(p->error));
        return NULL;
    }
    if (p->key)
        return Py_NewRef(p->key);
    return PyCapsule_New(p, NULL, retire);
}

/* A positive event is a callback. A negative event is destruction of
   its successful result. Callbacks two and three can both raise. */
PyObject *inspect_order(int which, int failures, PyObject *first, PyObject *second,
                        PyObject *bad_key, int *log)
{
    static const char *formats[] = {
        "(O&O&O&O&)", "[O&O&O&O&]", "{O&O&O&O&}", "[O&(O&O&)O&]",
        "{O&O&O&}O&", "{O&O&O&O&}"
    };
    if (which < 0 || which >= (int)(sizeof formats / sizeof *formats)) {
        PyErr_SetString(PyExc_ValueError, "unknown test format");
        return NULL;
    }
    int position = 0;
    struct event a = {log, &position, 1, NULL, which == 5 ? bad_key : NULL};
    struct event b = {log, &position, 2, failures & 1 ? first : NULL, NULL};
    struct event c = {log, &position, 3, failures & 2 ? second : NULL, NULL};
    struct event d = {log, &position, 4, NULL, NULL};
    PyObject *value = client_callbacks(formats[which], step, &a, step, &b, step, &c, step, &d);
    Py_XDECREF(value);
    PyObject *error = PyErr_GetRaisedException();
    return error ? error : Py_NewRef(Py_None);
}
