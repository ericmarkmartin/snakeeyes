#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_wide(int argc, wchar_t **argv)
{
    return Py_Main(argc, argv);
}

int client_bytes(int argc, char **argv)
{
    return Py_BytesMain(argc, argv);
}
