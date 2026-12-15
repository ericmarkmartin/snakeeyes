#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <pthread.h>

_Static_assert(_Generic((PyGILState_STATE)0, unsigned int: 1, default: 0),
               "expected an unsigned PyGILState_STATE enum");
_Static_assert(sizeof(PyGILState_STATE) == 4 &&
               PyGILState_LOCKED == 0 && PyGILState_UNLOCKED == 1,
               "unexpected enum size or values");

PyGILState_STATE client_ensure(void);
void client_release(PyGILState_STATE);
PyThreadState *client_this_state(void);
PyGILState_STATE client_balanced(void);
PyGILState_STATE client_nested(void);

static _Thread_local PyThreadState *expected;
static _Thread_local int cleared;

/* Python clears the thread dictionary before retiring the association.
   The destructor must still see the same attached thread state. */
static void during_clear(PyObject *capsule)
{
    (void)capsule;
    PyGILState_STATE state = client_ensure();
    cleared = state == PyGILState_LOCKED && client_this_state() == expected;
    client_release(state);
}

static void *fresh_worker(void *out)
{
    int *ok = out;
    if (client_this_state() != NULL ||
        client_balanced() != PyGILState_UNLOCKED ||
        client_this_state() != NULL ||
        client_nested() != PyGILState_LOCKED ||
        client_this_state() != NULL) {
        return NULL;
    }

    PyGILState_STATE outer = client_ensure();
    expected = client_this_state();
    PyGILState_STATE inner = client_ensure();
    int nested = outer == PyGILState_UNLOCKED && inner == PyGILState_LOCKED &&
                 expected != NULL && client_this_state() == expected;
    client_release(inner);
    nested = nested && client_this_state() == expected;

    PyObject *dict = PyThreadState_GetDict();
    PyObject *capsule = PyCapsule_New(&cleared, NULL, during_clear);
    int installed = dict && capsule &&
                    PyDict_SetItemString(dict, "release_test", capsule) == 0;
    Py_XDECREF(capsule);
    if (!installed) {
        PyErr_Clear();
    }
    cleared = 0;
    client_release(outer);
    *ok = installed && nested && cleared && client_this_state() == NULL;
    return NULL;
}

int check_fresh_worker(void)
{
    pthread_t thread;
    int ok = 0;
    if (pthread_create(&thread, NULL, fresh_worker, &ok) != 0) {
        return 0;
    }
    return pthread_join(thread, NULL) == 0 && ok;
}
