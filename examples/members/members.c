#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get(const char *receiver, PyMemberDef *value)
{
    return PyMember_GetOne(receiver, value);
}

int client_set(char *receiver, PyMemberDef *key, PyObject *value)
{
    return PyMember_SetOne(receiver, key, value);
}

/* For a Py_T_LONG field at offset zero. The exception, if any, is
   preserved. This read observes a successful -1 and a failed store. */
long client_read_back(long *receiver, PyMemberDef *key, PyObject *value)
{
    PyMember_SetOne((char *)receiver, key, value);
    return *receiver;
}

PyObject *client_set_get(char *receiver, PyMemberDef *key, PyObject *value)
{
    if (PyMember_SetOne(receiver, key, value) < 0)
        return NULL;
    return PyMember_GetOne(receiver, key);
}
