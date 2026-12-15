#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*initializer)(void);
int client_append(const char *, initializer);
int client_pair(const char *, initializer, initializer);

static const char key[] = "_snakeeyes_inittab";
static PyModuleDef definition = {
    PyModuleDef_HEAD_INIT,
    .m_name = key,
    .m_size = -1
};
static int first_calls;
static int second_calls;

static PyObject *first(void)
{
    ++first_calls;
    return PyModule_Create(&definition);
}

static PyObject *second(void)
{
    ++second_calls;
    return PyModule_Create(&definition);
}

int main(void)
{
    if (client_pair(key, first, second) || first_calls || second_calls)
        return 1;
    Py_Initialize();
    if (first_calls || second_calls)
        return 2;
    PyObject *module = PyImport_ImportModule(key);
    if (!module || first_calls != 0 || second_calls != 1)
        return 3;
    PyObject *again = PyImport_ImportModule(key);
    if (module != again || first_calls != 0 || second_calls != 1)
        return 4;
    Py_DECREF(again);
    Py_DECREF(module);
    if (Py_FinalizeEx() < 0)
        return 5;

    /* Entries must be registered again for a fresh runtime. */
    if (client_append(key, first))
        return 6;
    Py_Initialize();
    module = PyImport_ImportModule(key);
    if (!module || first_calls != 1 || second_calls != 1)
        return 7;
    Py_DECREF(module);
    return Py_FinalizeEx() < 0 ? 8 : 0;
}
