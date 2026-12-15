/* Only the fixed CPython objects below can see the capsules. No
   callback can retain a capsule past the lifetime of the log. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*builder)(void *);
extern PyObject *client_steps(PyObject *, const char *, builder, void *, builder, void *,
                              builder, void *, builder, void *);
extern PyObject *client_method_steps(PyObject *, const char *, const char *,
                                     builder, void *, builder, void *,
                                     builder, void *, builder, void *);

struct event {
    int *log;
    int *position;
    int id;
    int fail;
};

static void retire(PyObject *capsule)
{
    struct event *event = PyCapsule_GetPointer(capsule, NULL);
    if (event)
        event->log[(*event->position)++] = -event->id;
}

static PyObject *convert(void *data)
{
    struct event *event = data;
    event->log[(*event->position)++] = event->id + (PyErr_Occurred() ? 100 : 0);
    if (event->fail) {
        PyErr_SetString(event->id == 4 ? PyExc_ArithmeticError : PyExc_LookupError,
                        "converter failed");
        return NULL;
    }
    return PyCapsule_New(event, NULL, retire);
}

PyObject *inspect_order(int which, int failures, int *log)
{
    int pos = 0;
    struct event events[4];
    for (int i = 0; i < 4; i++)
        events[i] = (struct event){log, &pos, i + 1, failures & (1 << i)};
    const char *fmt = which == 1 ? "(O&O&O&O&)" : "O&O&O&O&";
    PyObject *target = Py_NewRef(Py_None);
    PyObject *result;
    if (which < 2)
        result = client_steps(target, fmt, convert, &events[0], convert, &events[1],
                              convert, &events[2], convert, &events[3]);
    else {
        const char *name = which == 2 ? "missing" : which == 3 ? "__doc__" : "__str__";
        result = client_method_steps(target, name, fmt, convert, &events[0], convert,
                                     &events[1], convert, &events[2], convert, &events[3]);
    }
    Py_DecRef(target);
    Py_XDECREF(result);
    PyObject *error = PyErr_GetRaisedException();
    return error ? error : Py_NewRef(Py_None);
}
