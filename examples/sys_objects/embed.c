#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_reset(void);
PyObject *client_get(const char *);

int main(void)
{
    client_reset();
    Py_Initialize();
    client_reset();
    PyObject *options = client_get("warnoptions");
    if (!options || PyList_Size(options) != 0 || PyErr_Occurred())
        return 1;
    return Py_FinalizeEx() < 0 ? 2 : 0;
}
