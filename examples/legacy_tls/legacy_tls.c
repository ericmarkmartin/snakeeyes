#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_create(void)
{
    return PyThread_create_key();
}

void client_delete(int key)
{
    PyThread_delete_key(key);
}

int client_set(int key, void *value)
{
    return PyThread_set_key_value(key, value);
}

void *client_get(int key)
{
    return PyThread_get_key_value(key);
}

void client_clear(int key)
{
    PyThread_delete_key_value(key);
}

void client_reinit(void)
{
    PyThread_ReInitTLS();
}

void *client_clear_then_get(int key)
{
    PyThread_delete_key_value(key);
    return PyThread_get_key_value(key);
}

int client_probe(void)
{
    int key = PyThread_create_key();
    if (key < 0)
        return 0;
    PyThread_delete_key(key);
    return 1;
}
