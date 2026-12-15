#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_strides(int dims, Py_ssize_t *shape, Py_ssize_t *strides,
                    int itemsize, char order)
{
    PyBuffer_FillContiguousStrides(dims, shape, strides, itemsize, order);
}

int client_contiguous(const Py_buffer *receiver, char index)
{
    return PyBuffer_IsContiguous(receiver, index);
}

void *client_pointer(const Py_buffer *receiver, const Py_ssize_t *value)
{
    return PyBuffer_GetPointer(receiver, value);
}

unsigned char client_read(const Py_buffer *receiver, const Py_ssize_t *value)
{
    return *(unsigned char *)PyBuffer_GetPointer(receiver, value);
}

Py_ssize_t client_format_size(const char *receiver)
{
    return PyBuffer_SizeFromFormat(receiver);
}
