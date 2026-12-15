#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <string.h>

const char *client_tag(void);
int client_compare(const char *);

int main(void)
{
    const char *tag = client_tag();
    if (!tag || strcmp(tag, "cpython-313") || client_compare("CPython-313"))
        return 1;
    Py_Initialize();
    if (client_tag() != tag)
        return 2;
    if (Py_FinalizeEx() < 0)
        return 3;
    return client_tag() != tag || strcmp(tag, "cpython-313");
}
