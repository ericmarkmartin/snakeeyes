#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_unpack(PyObject *receiver, Py_ssize_t *start, Py_ssize_t *stop,
                  Py_ssize_t *step)
{
    return PySlice_Unpack(receiver, start, stop, step);
}

Py_ssize_t client_adjust(Py_ssize_t length, Py_ssize_t *start, Py_ssize_t *stop,
                         Py_ssize_t step)
{
    return PySlice_AdjustIndices(length, start, stop, step);
}

int client_get(PyObject *receiver, Py_ssize_t length, Py_ssize_t *start,
               Py_ssize_t *stop, Py_ssize_t *step)
{
    return PySlice_GetIndices(receiver, length, start, stop, step);
}

/* Call the ABI symbol. The macro has a different failure write. */
#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
int client_get_ex(PyObject *receiver, Py_ssize_t length, Py_ssize_t *start,
                  Py_ssize_t *stop, Py_ssize_t *step, Py_ssize_t *count)
{
    return (PySlice_GetIndicesEx)(receiver, length, start, stop, step, count);
}

#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif

Py_ssize_t client_count(PyObject *receiver, Py_ssize_t length)
{
    Py_ssize_t start, stop, step;
    if (PySlice_Unpack(receiver, &start, &stop, &step))
        return -1L;
    return PySlice_AdjustIndices(length, &start, &stop, step);
}
