# Locale-independent C string operations

`Runtime/AsciiConversion.v` gives executable semantics for the comparison
and integer scanning functions from `Python/pystrcmp.c` and
`Python/mystrtoul.c` in CPython 3.13.15. The first different ASCII-folded
bytes determine the exact signed difference. A size bound clips each
string independently before comparison.

The scanner returns a value, an offset in the source string and an overflow
flag. It models the signed and unsigned variants separately. Only the signed
one consumes a sign. Its second whitespace scan can accept spaces after that
sign. A malformed radix prefix stops on the prefix letter. In automatic base
mode a leading zero without a prefix consumes further zeroes and whitespace.
The accumulator saturates at the first unrepresentable unsigned value and
scanning continues. Either direction of signed overflow produces `LONG_MAX`.
The range lemmas cover every result and keep the offset within the
NUL-terminated buffer.

`Iris/AsciiConversion.v` makes the error-number resource explicit. The
overflow flag selects `ERANGE`, and every other result preserves the
previous value. These calls need no Python interpreter state. The Caesium
binding selects LP64, requires bases zero or 2 through 36, and supports an
optional writable end-pointer slot. Comparison bounds are nonnegative.
Read shares allow aliases, including a pair of identical input pointers.
Bounded comparisons can also use unterminated prefixes of the requested
length.

`examples/ascii_conversion` includes a client that scans a decimal and
dereferences the resulting end pointer as an unsigned byte. Its proof
opens one byte of the input string at the reported offset and restores
the caller's original share. Reading the terminator yields zero. This
alone does not prove that a digit was parsed.
