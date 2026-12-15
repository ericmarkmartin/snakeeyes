#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_before(void)
{
    PyOS_BeforeFork();
}

void client_parent(void)
{
    PyOS_AfterFork_Parent();
}

void client_child(void)
{
    PyOS_AfterFork_Child();
}

void client_legacy(void)
{
    PyOS_AfterFork();
}

int client_fork(int (*duplicate)(void))
{
    PyOS_BeforeFork();
    int result = duplicate();
    if (result) {
        PyOS_AfterFork_Parent();
        return result;
    }
    PyOS_AfterFork_Child();
    return result;
}
