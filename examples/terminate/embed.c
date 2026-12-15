#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>

void client_exit(int);
void client_fatal(const char *);

static void after_python(void)
{
    fputs("registered cleanup ran\n", stderr);
}

int main(int argc, char **argv)
{
    struct rlimit no_core = {0, 0};
    if (setrlimit(RLIMIT_CORE, &no_core))
        return 91;
    if (argc == 2 && !strcmp(argv[1], "inactive"))
        client_exit(23);

    Py_InitializeEx(0);
    if (Py_AtExit(after_python))
        return 92;
    if (argc == 1)
        client_exit(0);
    if (!strcmp(argv[1], "fatal"))
        client_fatal("intentional termination test");
    if (!strcmp(argv[1], "flush")) {
        /* No flush method. This must override the requested status. */
        PyObject *bad = PyLong_FromLong(42);
        if (!bad || PySys_SetObject("stdout", bad))
            return 93;
        Py_DecRef(bad);
    }
    client_exit(23);
    return 94;
}
