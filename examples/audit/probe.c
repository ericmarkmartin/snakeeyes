/* Full-API observer only. PySys_AddAuditHook is outside the Limited API. */
#include <Python.h>
#include <string.h>

int client_empty(const char *);

static int calls;
static int failed;

static int second(const char *event, PyObject *args, void *data)
{
    if (!strcmp(event, "snakeeyes.grow")) {
        if (data != &calls || !PyTuple_Check(args) || calls != 1)
            failed = 1;
        ++calls;
    }
    if (!strcmp(event, "snakeeyes.reject"))
        failed = 1;
    return 0;
}

static int first(const char *event, PyObject *args, void *data)
{
    (void)data;
    if (!strcmp(event, "snakeeyes.grow")) {
        if (PyTuple_Size(args) != 0 || calls)
            failed = 1;
        ++calls;
        return PySys_AddAuditHook(second, &calls);
    }
    if (!strcmp(event, "snakeeyes.reject")) {
        PyErr_SetString(PyExc_ValueError, "audit failure");
        return -1;
    }
    if (!strcmp(event, "\xff"))
        ++calls;
    return 0;
}

int main(void)
{
    if (PySys_AddAuditHook(first, NULL))
        return 1;
    Py_Initialize();
    if (client_empty("snakeeyes.grow") || calls != 2 || failed)
        return 2;
    if (client_empty("snakeeyes.reject") != -1 || !PyErr_ExceptionMatches(PyExc_ValueError) || failed)
        return 3;
    PyErr_Clear();
    if (client_empty("\xff") || calls != 3)
        return 4;
    return Py_FinalizeEx() < 0 ? 5 : 0;
}
