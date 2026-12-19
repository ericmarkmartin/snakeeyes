#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* The caller keeps this object private while writing. A failed
   write must leave the diagnostic untouched and skip the query. */
int client_write_equal(PyObject *obj, Py_ssize_t index, Py_UCS4 ch,
                       const char *str, Py_ssize_t size)
{
    if (PyUnicode_WriteChar(obj, index, ch))
        return -1;
    return PyUnicode_EqualToUTF8AndSize(obj, str, size);
}
