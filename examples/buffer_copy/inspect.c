#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert('C' == 67 && 'F' == 70 && 'A' == 65, "copy order codes");
_Static_assert(PyBUF_FULL == 285 && PyBUF_FULL_RO == 284, "copy requests");
