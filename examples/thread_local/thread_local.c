#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_tss_t *client_alloc(void)
{
    return PyThread_tss_alloc();
}

void client_free(Py_tss_t *receiver)
{
    PyThread_tss_free(receiver);
}

int client_is_created(Py_tss_t *receiver)
{
    return PyThread_tss_is_created(receiver);
}

int client_create(Py_tss_t *receiver)
{
    return PyThread_tss_create(receiver);
}

void client_delete(Py_tss_t *receiver)
{
    PyThread_tss_delete(receiver);
}

int client_set(Py_tss_t *receiver, void *value)
{
    return PyThread_tss_set(receiver, value);
}

void *client_get(Py_tss_t *receiver)
{
    return PyThread_tss_get(receiver);
}

void *client_put(Py_tss_t *receiver, void *value)
{
    if (PyThread_tss_set(receiver, value))
        return NULL;
    return PyThread_tss_get(receiver);
}

int client_refresh(Py_tss_t *receiver)
{
    PyThread_tss_delete(receiver);
    return PyThread_tss_create(receiver);
}
