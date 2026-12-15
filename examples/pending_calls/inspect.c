#define Py_LIMITED_API 0x030D0000
#include <Python.h>

extern int client_add(int (*worker)(void *), void *payload);
extern int client_make(void);
extern int client_queue_or_release(PyThread_type_lock receiver);
extern int client_submit_then_make(int (*worker)(void *), void *payload);

/* PyDLL holds the GIL across each inspection. This keeps Python
   bytecode boundaries outside the individual queue assertions. */
static int ids[32], order[32], seen;
static unsigned long executed_on;
static int record(void *arg)
{
    if (seen >= 32) {
        PyErr_SetString(PyExc_RuntimeError, "too many notifications");
        return -1;
    }
    executed_on = PyThread_get_thread_ident();
    order[seen++] = *(int *)arg;
    return 0;
}

int inspect_full(void)
{
    if (client_make() != 0)
        return 0;
    seen = 0;
    for (int i = 0; i < 32; ++i) {
        ids[i] = i;
        if (client_add(record, &ids[i]) != 0)
            return 0;
    }
    if (client_add(record, &ids[0]) != -1 || PyErr_Occurred() ||
        client_submit_then_make(record, &ids[0]) != 1 || PyErr_Occurred())
        return 0;
    PyThread_type_lock lock = PyThread_allocate_lock();
    if (!lock || !PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    if (client_queue_or_release(lock) != 0 || !PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    PyThread_release_lock(lock);
    PyThread_free_lock(lock);
    if (seen != 0 || client_make() != 0 || seen != 32)
        return 0;
    for (int i = 0; i < 32; ++i) {
        if (order[i] != i)
            return 0;
    }
    return 1;
}

int inspect_release(void)
{
    PyThread_type_lock lock = PyThread_allocate_lock();
    if (!lock || !PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    if (client_queue_or_release(lock) != 1 || PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    if (client_make() != 0 || !PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    PyThread_release_lock(lock);
    PyThread_free_lock(lock);
    return 1;
}

static int reenter(void *arg)
{
    if (client_add(record, arg) != 0 || client_make() != 0 || seen != 0) {
        PyErr_SetString(PyExc_RuntimeError, "nested dispatch");
        return -1;
    }
    return 0;
}

static int repeat(void *arg)
{
    int *count = arg;
    ++*count;
    if (*count < 33 && client_add(repeat, arg) != 0) {
        PyErr_SetString(PyExc_RuntimeError, "requeue failed");
        return -1;
    }
    return 0;
}

int inspect_nested(void)
{
    static int count;
    seen = 0;
    if (client_submit_then_make(reenter, &ids[0]) != 0 || seen != 1)
        return 0;
    count = 0;
    if (client_submit_then_make(repeat, &count) != 0 || count != 32)
        return 0;
    return client_make() == 0 && count == 33;
}

static int fail(void *arg)
{
    if (record(arg) != 0)
        return -1;
    PyErr_SetString(PyExc_ValueError, "pending failure");
    return -1;
}

int inspect_error(void)
{
    seen = 0;
    if (client_add(fail, &ids[0]) != 0 || client_add(record, &ids[1]) != 0)
        return 0;
    if (client_make() != -1 || !PyErr_ExceptionMatches(PyExc_ValueError))
        return 0;
    PyErr_Clear();
    if (seen != 1 || order[0] != 0 || client_make() != 0 || seen != 2 || order[1] != 1)
        return 0;
    if (client_submit_then_make(fail, &ids[2]) != -1 ||
        !PyErr_ExceptionMatches(PyExc_ValueError))
        return 0;
    PyErr_Clear();
    return seen == 3;
}

int inspect_other(void)
{
    seen = 0;
    return client_submit_then_make(record, &ids[0]) == 0 && seen == 0;
}

int inspect_main(void)
{
    return client_make() == 0 && seen == 1 && executed_on == PyThread_get_thread_ident();
}
