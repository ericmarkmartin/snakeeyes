#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <pthread.h>

PyThreadState *client_thread(void);
PyThreadState *client_swap(PyThreadState *);
PyThreadState *client_save(void);
void client_restore(PyThreadState *);
void client_release(PyThreadState *);
void client_acquire(PyThreadState *);
uint64_t client_current_id(void);
PyInterpreterState *client_interpreter(void);

/* Each call from Python must return with the initial state attached. */
int check_pairs(void)
{
    PyThreadState *initial = client_thread();
    PyThreadState *old = client_swap(NULL);
    PyThreadState *detached = client_swap(old);
    if (old != initial || detached != NULL || client_thread() != initial) {
        return 0;
    }
    client_release(initial);
    client_acquire(initial);
    if (client_thread() != initial) {
        return 0;
    }
    old = client_save();
    client_restore(old);
    return old == initial && client_thread() == initial;
}

struct witness {
    PyInterpreterState *interp;
    uint64_t original;
    int ran;
};

static void *interfere(void *data)
{
    struct witness *w = data;
    PyGILState_STATE token = PyGILState_Ensure();
    w->ran = client_interpreter() == w->interp &&
             client_current_id() != w->original && PyErr_Occurred() == NULL;
    PyGILState_Release(token);
    return NULL;
}

/* The worker can enter Python before we reacquire the lock, even with
   a pending exception on the saved state. */
int check_handoff(PyObject *error)
{
    pthread_t worker;
    struct witness w = {client_interpreter(), client_current_id(), 0};
    if (pthread_create(&worker, NULL, interfere, &w) != 0) {
        return 0;
    }
    PyErr_SetRaisedException(Py_NewRef(error));
    PyThreadState *saved = client_save();
    int joined = pthread_join(worker, NULL);
    client_restore(saved);
    PyObject *pending = PyErr_GetRaisedException();
    int ok = !joined && w.ran && pending == error &&
             client_thread() == saved && client_current_id() == w.original;
    Py_XDECREF(pending);
    return ok;
}
