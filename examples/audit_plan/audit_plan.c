#define Py_LIMITED_API 0x030D0000
#include <Python.h>

typedef PyObject *(*builder)(void *);

// snakeeyes-variadic PySys_Audit() as empty
int client_no_values(const char *event, const char *fmt)
{
    return PySys_Audit(event, fmt);
}

// snakeeyes-variadic PySys_Audit(PyObject *, int, const char *, Py_ssize_t) as mixed
int client_mixed(const char *event, const char *fmt, PyObject *item, int number,
                 const char *data, Py_ssize_t size)
{
    return PySys_Audit(event, fmt, item, number, data, size);
}

// snakeeyes-variadic PySys_Audit(builder, void *) as one
int client_convert(const char *event, const char *fmt, builder make, void *arg)
{
    return PySys_Audit(event, fmt, make, arg);
}

// snakeeyes-variadic PySys_Audit(builder, void *, builder, void *) as pair
int client_pair(const char *event, const char *fmt, builder a, void *arg_a, builder b, void *arg_b)
{
    return PySys_Audit(event, fmt, a, arg_a, b, arg_b);
}
