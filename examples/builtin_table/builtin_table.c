#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*initializer)(void);

int client_append(const char *name, initializer init)
{
    return PyImport_AppendInittab(name, init);
}

int client_pair(const char *name, initializer first, initializer second)
{
    if (PyImport_AppendInittab(name, first)) {
        return 1;
    }
    return PyImport_AppendInittab(name, second);
}
