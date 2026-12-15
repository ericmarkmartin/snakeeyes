#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyThreadState *client_new_thread(PyInterpreterState *receiver)
{
    return PyThreadState_New(receiver);
}

void client_clear_thread(PyThreadState *receiver)
{
    PyThreadState_Clear(receiver);
}

void client_delete_thread(PyThreadState *receiver)
{
    PyThreadState_Delete(receiver);
}

PyInterpreterState *client_new_interpreter(void)
{
    return PyInterpreterState_New();
}

void client_clear_interpreter(PyInterpreterState *receiver)
{
    PyInterpreterState_Clear(receiver);
}

void client_delete_interpreter(PyInterpreterState *receiver)
{
    PyInterpreterState_Delete(receiver);
}

/* The spare thread is never attached. Only a successful allocation
   needs cleanup, and deletion requires the result of clearing. */
int client_temporary(PyInterpreterState *receiver)
{
    PyThreadState *temp = PyThreadState_New(receiver);
    if (temp) {
        PyThreadState_Clear(temp);
        PyThreadState_Delete(temp);
        return 1;
    }
    return 0;
}
