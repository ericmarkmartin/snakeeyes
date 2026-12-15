#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_init(void)
{
    PyThread_init_thread();
}

unsigned long client_ident(void)
{
    return PyThread_get_thread_ident();
}

unsigned long client_native_id(void)
{
    return PyThread_get_thread_native_id();
}

size_t client_stacksize(void)
{
    return PyThread_get_stacksize();
}

int client_set_stacksize(size_t value)
{
    return PyThread_set_stacksize(value);
}

PyObject *client_info(void)
{
    return PyThread_GetInfo();
}

size_t client_configure(size_t value)
{
    PyThread_set_stacksize(value);
    return PyThread_get_stacksize();
}

unsigned long client_initialized_ident(void)
{
    PyThread_init_thread();
    return PyThread_get_thread_ident();
}
