#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>
_Static_assert(sizeof(Py_buffer) == 80 && _Alignof(Py_buffer) == 8, "Py_buffer size");
_Static_assert(offsetof(Py_buffer, buf) == 0 && offsetof(Py_buffer, obj) == 8 &&
               offsetof(Py_buffer, len) == 16 && offsetof(Py_buffer, itemsize) == 24 &&
               offsetof(Py_buffer, readonly) == 32 && offsetof(Py_buffer, ndim) == 36 &&
               offsetof(Py_buffer, format) == 40 && offsetof(Py_buffer, shape) == 48 &&
               offsetof(Py_buffer, strides) == 56 && offsetof(Py_buffer, suboffsets) == 64 &&
               offsetof(Py_buffer, internal) == 72, "Py_buffer fields");
_Static_assert(PyBUF_MAX_NDIM == 64 && 'F' == 70 && 'C' == 67 && 'A' == 65,
               "buffer dimensions and orders");
