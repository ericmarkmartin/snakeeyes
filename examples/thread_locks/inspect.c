#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert(sizeof(PyLockStatus) == 4 &&
               _Generic((PyLockStatus)0, unsigned int: 1, default: 0),
               "the timed lock result uses u32 on this target");
_Static_assert(PY_LOCK_FAILURE == 0 && PY_LOCK_ACQUIRED == 1 && PY_LOCK_INTR == 2,
               "lock code mismatch");
_Static_assert(sizeof(PY_TIMEOUT_T) == 8 && ((PY_TIMEOUT_T)-1) < 0, "expected i64");
_Static_assert(_Generic(&PyThread_release_lock, void (*)(PyThread_type_lock): 1, default: 0),
               "release returns void");
