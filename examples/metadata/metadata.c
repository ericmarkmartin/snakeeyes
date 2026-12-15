#define Py_LIMITED_API 0x030D0000
#include <Python.h>

const char *client_build(void)
{
    return Py_GetBuildInfo();
}

const char *client_compiler(void)
{
    return Py_GetCompiler();
}

const char *client_copyright(void)
{
    return Py_GetCopyright();
}

const char *client_platform(void)
{
    return Py_GetPlatform();
}

const char *client_version(void)
{
    return Py_GetVersion();
}

unsigned char client_version_initial(void)
{
    return *(const unsigned char *)Py_GetVersion();
}

int client_compare_platform(const char *receiver)
{
    return PyOS_mystricmp(Py_GetPlatform(), receiver);
}

/* The six deprecated getters remain in the 3.13 Limited API. */
#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
wchar_t *client_path(void)
{
    return Py_GetPath();
}

wchar_t *client_prefix(void)
{
    return Py_GetPrefix();
}

wchar_t *client_exec_prefix(void)
{
    return Py_GetExecPrefix();
}

wchar_t *client_program_full_path(void)
{
    return Py_GetProgramFullPath();
}

wchar_t *client_program_name(void)
{
    return Py_GetProgramName();
}

wchar_t *client_home(void)
{
    return Py_GetPythonHome();
}

wchar_t client_prefix_initial(void)
{
    const wchar_t *prefix = Py_GetPrefix();
    if (prefix) {
        return *prefix;
    }
    return 0;
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
