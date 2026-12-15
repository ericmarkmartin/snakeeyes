#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_empty(const char *);
int client_empty_tuple(const char *);

int main(void)
{
    if (client_empty("snakeeyes.startup") || client_empty_tuple("snakeeyes.startup"))
        return 1;
    Py_Initialize();
    if (client_empty("snakeeyes.active") || client_empty_tuple("snakeeyes.active"))
        return 2;
    return Py_FinalizeEx() < 0 ? 3 : 0;
}
