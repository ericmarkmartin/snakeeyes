#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_exec(const char *name, PyObject *code)
{
    return PyImport_ExecCodeModule(name, code);
}

PyObject *client_exec_ex(const char *name, PyObject *code, const char *path)
{
    return PyImport_ExecCodeModuleEx(name, code, path);
}

PyObject *client_exec_paths(const char *name, PyObject *code,
                            const char *path, const char *cached)
{
    return PyImport_ExecCodeModuleWithPathnames(name, code, path, cached);
}

PyObject *client_exec_objects(PyObject *name, PyObject *code,
                              PyObject *path, PyObject *cached)
{
    return PyImport_ExecCodeModuleObject(name, code, path, cached);
}

PyObject *client_publish(const char *source, const char *name)
{
    PyObject *code = Py_CompileString(source, name, Py_file_input);
    if (code) {
        PyObject *module = PyImport_ExecCodeModule(name, code);
        Py_DecRef(code);
        return module;
    }
    return NULL;
}
