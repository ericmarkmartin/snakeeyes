#include <unistd.h>

/* These notifications run after interpreter teardown. */
void mark_first(void)
{
    if (write(STDOUT_FILENO, "a", 1) != 1) {
        _exit(92);
    }
}

void mark_second(void)
{
    if (write(STDOUT_FILENO, "b", 1) != 1) {
        _exit(93);
    }
}
