#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdint.h>

_Static_assert(sizeof(size_t) == 8 && sizeof(Py_ssize_t) == 8, "64-bit counts");
_Static_assert(PY_VECTORCALL_ARGUMENTS_OFFSET == UINT64_C(0x8000000000000000), "offset flag");
