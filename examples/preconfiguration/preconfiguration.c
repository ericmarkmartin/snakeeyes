#define Py_LIMITED_API 0x030D0000
#ifdef __cerb__
#define __cerbty_wchar_t int
#endif
#include <Python.h>
#ifndef __cerb__
_Static_assert(sizeof(wchar_t) == 4 && _Generic((wchar_t)0, int: 1, default: 0),
               "Preconfiguration requires 32-bit signed wchar_t");
#endif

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
