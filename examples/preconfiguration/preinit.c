/* Link the exact shared client library in a process that has never
   initialized an interpreter. */
#include <wchar.h>

void client_program(const wchar_t *);
void client_home(const wchar_t *);
wchar_t *client_program_copy(const wchar_t *);
wchar_t *client_home_copy(const wchar_t *);
wchar_t *client_replace(const wchar_t *, const wchar_t *);
wchar_t *client_configure(const wchar_t *, const wchar_t *);

static const wchar_t program[] = L"/opt/runner-\u03b1";
static const wchar_t home[] = L"/opt/home-\U0001f40d";
static const wchar_t other[] = L"different";
static const wchar_t empty[] = L"";

static int copied(const wchar_t *original, const wchar_t *result)
{
    return result && result != original && wcscmp(original, result) == 0;
}

int main(void)
{
    if (client_home_copy(NULL) || client_program_copy(empty))
        return 1;
    if (!copied(program, client_program_copy(program)))
        return 2;
    if (!copied(home, client_home_copy(home)))
        return 3;
    if (!copied(other, client_replace(program, other)))
        return 4;
    if (!copied(other, client_replace(other, other)))
        return 5;
    if (!copied(program, client_configure(program, home)))
        return 6;
    if (!copied(program, client_configure(program, program)))
        return 7;
    if (client_replace(other, NULL) || client_replace(program, empty))
        return 8;
    if (client_home_copy(empty) || client_configure(NULL, home))
        return 9;
    client_program(program);
    client_home(home);
    if (client_program_copy(NULL) || client_home_copy(NULL))
        return 10;
    return 0;
}
