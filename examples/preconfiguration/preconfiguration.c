#define Py_LIMITED_API 0x030D0000
#include <Python.h>

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif

void client_program(const wchar_t *receiver)
{
    Py_SetProgramName(receiver);
}

void client_home(const wchar_t *receiver)
{
    Py_SetPythonHome(receiver);
}

wchar_t *client_program_copy(const wchar_t *receiver)
{
    Py_SetProgramName(receiver);
    return Py_GetProgramName();
}

wchar_t *client_home_copy(const wchar_t *receiver)
{
    Py_SetPythonHome(receiver);
    return Py_GetPythonHome();
}

wchar_t *client_replace(const wchar_t *receiver, const wchar_t *value)
{
    Py_SetProgramName(receiver);
    Py_SetProgramName(value);
    return Py_GetProgramName();
}

wchar_t *client_configure(const wchar_t *receiver, const wchar_t *value)
{
    Py_SetProgramName(receiver);
    Py_SetPythonHome(value);
    return Py_GetProgramName();
}

#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
