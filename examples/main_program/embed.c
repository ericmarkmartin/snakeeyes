#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdio.h>
#include <string.h>
#include <wchar.h>

int client_wide(int, wchar_t **);
int client_bytes(int, char **);

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
static int clean(int ran)
{
    return !Py_IsInitialized() && Py_IsFinalizing() == ran &&
           !Py_GetProgramName() && !Py_GetPythonHome();
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif

int main(int argc, char **argv)
{
    /* The test runner invokes this branch in a separate process. */
    if (argc > 2) {
        int rc;
        if (!strcmp(argv[1], "wide")) {
            wchar_t *args[16], words[16][1024];
            if (argc - 2 >= 16)
                return 81;
            for (int i = 2; i < argc; i++) {
                if (strlen(argv[i]) >= 1024)
                    return 82;
                for (size_t k = 0; k <= strlen(argv[i]); k++)
                    words[i-2][k] = (unsigned char)argv[i][k];
                args[i-2] = words[i-2];
            }
            args[argc-2] = NULL;
            rc = client_wide(argc-2, args);
        }
        else {
            rc = client_bytes(argc-2, argv+2);
        }
        if (Py_IsInitialized())
            return 83;
        printf("driver returned %d %d\n", rc, Py_IsFinalizing());
        return 0;
    }

    wchar_t program[] = L"python3";
    wchar_t argument[] = L"\U0001f40d";
    wchar_t *wide[] = {program, L"-c",
        L"import sys; assert sys.argv == ['-c', chr(0x1f40d), '--help']", argument, L"--help", NULL};
    if (client_wide(5, wide) != 0 || !clean(1) ||
        wcscmp(program, L"python3") || wcscmp(argument, L"\U0001f40d"))
        return 1;

    char tail[] = "client";
    char *bytes[] = {"python3", "-c", "import sys; assert sys.argv == ['-c', 'client']", tail, NULL};
    if (client_bytes(4, bytes) != 0 || !clean(1) || strcmp(tail, "client"))
        return 2;
    char *version[] = {"python3", "--version", NULL};
    if (client_bytes(2, version) != 0 || !clean(0))
        return 3;
    return 0;
}
