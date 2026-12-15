#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyThread_type_lock client_allocate(void)
{
    return PyThread_allocate_lock();
}

void client_free(PyThread_type_lock receiver)
{
    PyThread_free_lock(receiver);
}

int client_acquire(PyThread_type_lock receiver, int index)
{
    return PyThread_acquire_lock(receiver, index);
}

PyLockStatus client_timed(PyThread_type_lock receiver, PY_TIMEOUT_T timeout, int interrupt)
{
    return PyThread_acquire_lock_timed(receiver, timeout, interrupt);
}

void client_release(PyThread_type_lock receiver)
{
    PyThread_release_lock(receiver);
}

int client_attempt(PyThread_type_lock receiver)
{
    if (PyThread_acquire_lock(receiver, NOWAIT_LOCK)) {
        PyThread_release_lock(receiver);
        return 1;
    }
    return 0;
}

int client_temporary(void)
{
    PyThread_type_lock lock = PyThread_allocate_lock();
    if (lock) {
        PyThread_free_lock(lock);
        return 1;
    }
    return 0;
}
