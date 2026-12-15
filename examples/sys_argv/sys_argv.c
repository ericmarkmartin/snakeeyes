#define Py_LIMITED_API 0x030D0000
#include <Python.h>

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
