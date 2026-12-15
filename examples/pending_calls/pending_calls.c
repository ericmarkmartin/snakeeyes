#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_add(int (*worker)(void *), void *payload)
{
    return Py_AddPendingCall(worker, payload);
}

int client_make(void)
{
    return Py_MakePendingCalls();
}

int client_notify(void *receiver)
{
    PyThread_release_lock(receiver);
    return 0;
}

int client_queue_or_release(PyThread_type_lock receiver)
{
    if (Py_AddPendingCall(client_notify, receiver)) {
        PyThread_release_lock(receiver);
        return 0;
    }
    return 1;
}

int client_submit_then_make(int (*worker)(void *), void *payload)
{
    if (Py_AddPendingCall(worker, payload))
        return 1;
    return Py_MakePendingCalls();
}
