#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert(PyBUF_SIMPLE == 0 && PyBUF_WRITABLE == 1 &&
               PyBUF_FORMAT == 4 && PyBUF_ND == 8 && PyBUF_STRIDES == 24 &&
               PyBUF_C_CONTIGUOUS == 56 && PyBUF_F_CONTIGUOUS == 88 &&
               PyBUF_ANY_CONTIGUOUS == 152 && PyBUF_INDIRECT == 280 &&
               PyBUF_FULL_RO == 284 && PyBUF_FULL == 285 &&
               PyBUF_READ == 256 && PyBUF_WRITE == 512, "request flag values");
