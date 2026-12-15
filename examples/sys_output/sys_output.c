#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PySys_WriteStdout(const char *)
// snakeeyes-variadic PySys_WriteStderr(const char *)
// snakeeyes-variadic PySys_FormatStdout(const char *)
// snakeeyes-variadic PySys_FormatStderr(const char *)

void client_write_stdout(const char *receiver, const char *value)
{
    PySys_WriteStdout(receiver, value);
}

void client_write_stderr(const char *receiver, const char *value)
{
    PySys_WriteStderr(receiver, value);
}

void client_format_stdout(const char *receiver, const char *value)
{
    PySys_FormatStdout(receiver, value);
}

void client_format_stderr(const char *receiver, const char *value)
{
    PySys_FormatStderr(receiver, value);
}

void client_mirror(const char *receiver, const char *value)
{
    PySys_WriteStdout(receiver, value);
    PySys_FormatStderr(receiver, value);
}
