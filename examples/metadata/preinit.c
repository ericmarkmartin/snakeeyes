/* A fresh embedded process can check the initially empty path snapshot. */
#include <wchar.h>

const char *client_build(void);
const char *client_compiler(void);
const char *client_platform(void);
const char *client_version(void);
wchar_t *client_path(void);
wchar_t *client_prefix(void);
wchar_t *client_exec_prefix(void);
wchar_t *client_program_full_path(void);
wchar_t *client_program_name(void);
wchar_t *client_home(void);
wchar_t client_prefix_initial(void);

int main(void)
{
    if (!client_version() || !client_build() || !client_compiler() || !client_platform())
        return 1;
    if (client_prefix_initial() || client_path() || client_prefix() || client_exec_prefix())
        return 2;
    if (client_program_full_path() || client_program_name() || client_home())
        return 3;
    return 0;
}
