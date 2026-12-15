#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <limits.h>

unsigned long client_start(void (*worker)(void *), void *payload)
{
    return PyThread_start_new_thread(worker, payload);
}

void client_notify(void *receiver)
{
    PyThread_release_lock(receiver);
}

unsigned long client_transfer(PyThread_type_lock receiver)
{
    return PyThread_start_new_thread(client_notify, receiver);
}

int client_transfer_or_release(PyThread_type_lock receiver)
{
    if (client_transfer(receiver) == ULONG_MAX) {
        PyThread_release_lock(receiver);
        return 0;
    }
    return 1;
}

void client_exit(void)
{
    PyThread_exit_thread();
}
