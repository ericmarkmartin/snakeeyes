#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_open(int fd, const char *name, const char *mode, int buffering,
                      const char *encoding, const char *errors,
                      const char *newline, int closefd)
{
    return PyFile_FromFd(fd, name, mode, buffering, encoding, errors, newline, closefd);
}

PyObject *client_line(PyObject *receiver, int index)
{
    return PyFile_GetLine(receiver, index);
}

int client_descriptor(PyObject *receiver)
{
    return PyObject_AsFileDescriptor(receiver);
}

int client_object(PyObject *item, PyObject *file, int flags)
{
    return PyFile_WriteObject(item, file, flags);
}

int client_text(const char *receiver, PyObject *value)
{
    return PyFile_WriteString(receiver, value);
}

int client_echo(PyObject *receiver)
{
    PyObject *line = PyFile_GetLine(receiver, 0);
    if (line) {
        int status = PyFile_WriteObject(line, receiver, Py_PRINT_RAW);
        Py_DecRef(line);
        return status;
    }
    return -1;
}
