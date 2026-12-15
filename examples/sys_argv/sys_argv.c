#define Py_LIMITED_API 0x030D0000
#ifdef __cerb__
#define __cerbty_wchar_t int
#endif
#include <Python.h>
#ifndef __cerb__
_Static_assert(sizeof(wchar_t) == 4 && _Generic((wchar_t)0, int: 1, default: 0),
               "SysArgv requires 32-bit signed wchar_t");
#endif

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
void client_set(int argc, wchar_t **argv)
{
    PySys_SetArgv(argc, argv);
}

void client_set_ex(int argc, wchar_t **argv, int update)
{
    PySys_SetArgvEx(argc, argv, update);
}

void client_reset(void)
{
    PySys_SetArgvEx(0, NULL, 0);
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
