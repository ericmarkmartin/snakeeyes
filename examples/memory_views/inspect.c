#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert(PyBUF_READ == 256 && PyBUF_WRITE == 512 && PyBUF_FULL_RO == 284,
               "view mode and request constants");
