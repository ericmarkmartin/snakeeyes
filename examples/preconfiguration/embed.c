#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <wchar.h>

wchar_t *client_configure(const wchar_t *, const wchar_t *);

static const wchar_t requested[] = L"python3";
static const wchar_t empty[] = L"";

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
int main(void)
{
    if (Py_IsInitialized())
        return 1;
    wchar_t *first = client_configure(requested, empty);
    if (!first || first == requested || wcscmp(first, requested) || Py_GetPythonHome())
        return 2;
    Py_Initialize();
    /* Startup can replace the first pointer. Query the updated state. */
    wchar_t *active = Py_GetProgramName();
    if (!active || wcscmp(active, requested) || !Py_IsInitialized())
        return 3;
    if (Py_FinalizeEx() < 0)
        return 4;
    wchar_t *saved = Py_GetProgramName();
    if (!saved || wcscmp(saved, requested) || Py_IsInitialized())
        return 5;
    Py_Initialize();
    active = Py_GetProgramName();
    if (!active || wcscmp(active, requested))
        return 6;
    return Py_FinalizeEx() < 0 ? 7 : 0;
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
