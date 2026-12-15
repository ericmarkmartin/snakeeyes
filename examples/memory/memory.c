#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void *client_raw_malloc(size_t size)
{
    return PyMem_RawMalloc(size);
}

void *client_raw_calloc(size_t count, size_t size)
{
    return PyMem_RawCalloc(count, size);
}

void *client_raw_realloc(void *receiver, size_t size)
{
    return PyMem_RawRealloc(receiver, size);
}

void client_raw_free(void *receiver)
{
    PyMem_RawFree(receiver);
}

void *client_mem_malloc(size_t size)
{
    return PyMem_Malloc(size);
}

void *client_mem_calloc(size_t count, size_t size)
{
    return PyMem_Calloc(count, size);
}

void *client_mem_realloc(void *receiver, size_t size)
{
    return PyMem_Realloc(receiver, size);
}

void client_mem_free(void *receiver)
{
    PyMem_Free(receiver);
}

void *client_obj_malloc(size_t size)
{
    return PyObject_Malloc(size);
}

void *client_obj_calloc(size_t count, size_t size)
{
    return PyObject_Calloc(count, size);
}

void *client_obj_realloc(void *receiver, size_t size)
{
    return PyObject_Realloc(receiver, size);
}

void client_obj_free(void *receiver)
{
    PyObject_Free(receiver);
}

/* On failure the caller still owns the entire original block. */
void *client_resize_or_keep(void *receiver, size_t size)
{
    void *resized = PyMem_Realloc(receiver, size);
    if (resized) {
        return resized;
    }
    return receiver;
}

/* Read initialized memory and free exactly the successful allocation. */
int client_read_zero(void)
{
    unsigned char *data = PyMem_Calloc(1UL, 1UL);
    if (data) {
        int first = *data;
        PyMem_Free(data);
        return first;
    }
    return -1;
}
