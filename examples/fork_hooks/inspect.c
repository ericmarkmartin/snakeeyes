#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <unistd.h>

extern void client_before(void);
extern void client_parent(void);
extern void client_legacy(void);
extern int client_fork(int (*duplicate)(void));

_Static_assert(sizeof(pid_t) == sizeof(int) && (pid_t)-1 < 0,
               "the test host reports signed int process IDs");

static int copy_process(void)
{
    return (int)fork();
}

static int simulate_failure(void)
{
    return -1;
}

int inspect_failure(void)
{
    return client_fork(simulate_failure);
}

int inspect_fork(int legacy)
{
    if (!legacy)
        return client_fork(copy_process);

    client_before();
    int result = copy_process();
    if (result)
        client_parent();
    else
        client_legacy();
    return result;
}
