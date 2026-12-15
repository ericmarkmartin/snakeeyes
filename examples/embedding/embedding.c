#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_initialize(void)
{
    Py_Initialize();
}

void client_initialize_ex(int signals)
{
    Py_InitializeEx(signals);
}

void client_finalize(void)
{
    Py_Finalize();
}

int client_finalize_ex(void)
{
    return Py_FinalizeEx();
}

int client_initialized(void)
{
    return Py_IsInitialized();
}

int client_finalizing(void)
{
    return Py_IsFinalizing();
}

int client_probe(void)
{
    if (Py_IsInitialized())
        return 2;
    return Py_IsFinalizing();
}

int client_cycle(void)
{
    Py_InitializeEx(0);
    Py_Initialize();
    return Py_FinalizeEx();
}

int client_repeated(void)
{
    Py_Finalize();
    return Py_FinalizeEx();
}
