#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <limits.h>
#include <pthread.h>

_Static_assert(sizeof(unsigned long) == 8, "the thread ID result uses u64");

extern unsigned long client_start(void (*worker)(void *), void *payload);
extern int client_transfer_or_release(PyThread_type_lock receiver);
extern void client_exit(void);

/* Static lifetime covers even a timed-out parent. Only the callback
   writes the result. Acquiring the gate orders the parent's read. */
static struct {
    PyThread_type_lock gate;
    unsigned long ident;
} report;

static void record_identity(void *arg)
{
    if (arg == &report) {
        report.ident = PyThread_get_thread_ident();
        PyThread_release_lock(report.gate);
    }
}

int inspect_launch(void)
{
    report.gate = PyThread_allocate_lock();
    if (!report.gate || !PyThread_acquire_lock(report.gate, NOWAIT_LOCK))
        return 0;
    unsigned long parent = PyThread_get_thread_ident();
    unsigned long id = client_start(record_identity, &report);
    if (id == ULONG_MAX) {
        PyThread_release_lock(report.gate);
        PyThread_free_lock(report.gate);
        return 0;
    }
    if (PyThread_acquire_lock_timed(report.gate, 5000000, 0) != PY_LOCK_ACQUIRED)
        return 0;
    int same = (id == report.ident && id != parent);
    PyThread_release_lock(report.gate);
    PyThread_free_lock(report.gate);
    return same;
}

int inspect_transfer(void)
{
    PyThread_type_lock lock = PyThread_allocate_lock();
    if (!lock || !PyThread_acquire_lock(lock, NOWAIT_LOCK))
        return 0;
    int submitted = client_transfer_or_release(lock);
    if (PyThread_acquire_lock_timed(lock, 5000000, 0) != PY_LOCK_ACQUIRED)
        return 0;
    PyThread_release_lock(lock);
    PyThread_free_lock(lock);
    return submitted;
}

/* A dedicated pthread runs only this C call chain. No Python or
   ctypes frames are unwound by PyThread_exit_thread. */
static void *exit_runner(void *would_return)
{
    client_exit();
    return would_return;
}

int inspect_exit(void)
{
    pthread_t thread;
    static int would_return;
    void *result = &would_return;
    PyThread_init_thread();
    if (pthread_create(&thread, NULL, exit_runner, &would_return) != 0)
        return 0;
    return pthread_join(thread, &result) == 0 && result == NULL;
}
