#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <pthread.h>

PyObject *client_thread_dict(void);
PyObject *client_interpreter_dict(PyInterpreterState *);
PyObject *client_keep_dict(void);
PyFrameObject *client_current_frame(void);

void drop_owned(PyObject *obj)
{
    Py_XDECREF(obj);
}

struct sample {
    PyObject *main_dict;
    PyObject *shared;
    PyObject *kept;
    int ok;
};

static void *observe(void *data)
{
    struct sample *s = data;
    PyGILState_STATE token = PyGILState_Ensure();
    PyFrameObject *frame = client_current_frame();
    s->kept = client_keep_dict();
    s->ok = !frame && !PyErr_Occurred() &&
            s->kept && s->kept != s->main_dict && s->kept == client_thread_dict() &&
            client_interpreter_dict(PyInterpreterState_Get()) == s->shared;
    Py_XDECREF((PyObject *)frame);
    PyGILState_Release(token);
    return NULL;
}

int check_worker(void)
{
    struct sample s = {client_thread_dict(), client_interpreter_dict(PyInterpreterState_Get()), NULL, 0};
    pthread_t worker;
    if (pthread_create(&worker, NULL, observe, &s) != 0) {
        return 0;
    }
    Py_BEGIN_ALLOW_THREADS
    if (pthread_join(worker, NULL) != 0) {
        Py_BLOCK_THREADS
        return 0;
    }
    Py_END_ALLOW_THREADS
    /* Only the strong reference leaves the worker's lifetime. */
    int ok = s.ok && PyDict_Check(s.kept);
    Py_XDECREF(s.kept);
    return ok;
}
