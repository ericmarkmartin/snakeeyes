#define _GNU_SOURCE
#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <signal.h>

extern PyOS_sighandler_t client_get(int number);
extern PyOS_sighandler_t client_set(int number, PyOS_sighandler_t handler);
extern PyOS_sighandler_t client_set_then_get(int number, PyOS_sighandler_t handler);

static void unused_handler(int number)
{
    (void)number;
}

/* No signal is sent. Restore the original action including its mask
   and flags with sigaction, even on a failed check. */
int inspect_signals(void)
{
    struct sigaction saved, configured, observed;
    if (sigaction(SIGUSR1, NULL, &saved) != 0)
        return 0;
    configured = saved;
    configured.sa_handler = unused_handler;
    sigemptyset(&configured.sa_mask);
    sigaddset(&configured.sa_mask, SIGUSR2);
    configured.sa_flags = SA_RESTART;
    if (sigaction(SIGUSR1, &configured, NULL) != 0)
        return 0;
    int ok = SIG_DFL == NULL && client_get(SIGUSR1) == unused_handler &&
             client_set(SIGUSR1, SIG_IGN) == unused_handler &&
             client_get(SIGUSR1) == SIG_IGN &&
             client_set_then_get(SIGUSR1, unused_handler) == unused_handler &&
             sigaction(SIGUSR1, NULL, &observed) == 0 &&
             (observed.sa_flags & SA_ONSTACK) != 0 &&
             (observed.sa_flags & SA_RESTART) == 0 &&
             sigismember(&observed.sa_mask, SIGUSR2) == 0 &&
             client_set_then_get(SIGUSR1, SIG_DFL) == SIG_DFL;
    if (sigaction(SIGUSR1, &saved, NULL) != 0)
        return 0;
    return ok && client_get(0) == SIG_ERR &&
           client_set(0, SIG_IGN) == SIG_ERR &&
           client_get(SIGKILL) == SIG_DFL &&
           client_set(SIGKILL, SIG_IGN) == SIG_ERR &&
           client_get(SIGKILL) == SIG_DFL;
}
