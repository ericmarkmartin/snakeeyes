#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PySys_Audit()
// snakeeyes-variadic PySys_Audit(PyObject *)

int client_tuple(const char *receiver, PyObject *value)
{
    return PySys_AuditTuple(receiver, value);
}

int client_empty(const char *receiver)
{
    return PySys_Audit(receiver, NULL);
}

int client_empty_tuple(const char *receiver)
{
    return PySys_AuditTuple(receiver, NULL);
}

int client_object(const char *event, const char *format, PyObject *value)
{
    return PySys_Audit(event, format, value);
}
