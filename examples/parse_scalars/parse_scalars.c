#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(int *)
// snakeeyes-variadic PyArg_ParseTuple(int *, Py_ssize_t *)
// snakeeyes-variadic PyArg_ParseTuple(unsigned char *, short *, unsigned short *)
// snakeeyes-variadic PyArg_ParseTuple(char *, int *, int *, int *)
// snakeeyes-variadic PyArg_ParseTuple(unsigned int *, long *, unsigned long *, long long *, unsigned long long *)

int client_scalar(PyObject *args, const char *fmt, int *out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_read_scalar(PyObject *args, const char *fmt)
{
    int value;
    if (PyArg_ParseTuple(args, fmt, &value))
        return value;
    return -1;
}

int client_pair(PyObject *args, const char *fmt, int *flag, Py_ssize_t *count)
{
    return PyArg_ParseTuple(args, fmt, flag, count);
}

int client_small(PyObject *args, const char *fmt,
                 unsigned char *byte, short *number, unsigned short *mask)
{
    return PyArg_ParseTuple(args, fmt, byte, number, mask);
}

int client_chars(PyObject *args, const char *fmt,
                 char *octet, int *point, int *flag, int *number)
{
    return PyArg_ParseTuple(args, fmt, octet, point, flag, number);
}

int client_words(PyObject *args, const char *fmt, unsigned int *bits,
                 long *number, unsigned long *mask,
                 long long *wide, unsigned long long *full)
{
    return PyArg_ParseTuple(args, fmt, bits, number, mask, wide, full);
}
