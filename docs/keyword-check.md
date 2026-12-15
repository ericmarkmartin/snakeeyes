# Checking keyword dictionaries

`PyArg_ValidateKeywordArguments` returns one for a dictionary whose live
keys are Unicode objects, including subclasses. Two cases return zero.
An invalid key raises `TypeError`. A non-dictionary receiver raises
`SystemError`. The two branches follow `Python/getargs.c` in CPython
3.13.15. The proof distinguishes them using the exception indicator.

`Runtime/GraphKeywords.v` gives the verdict and characterizes the first
offending key. `Iris/KeywordScan.v` checks the general-table path from
`_PyDict_HasOnlyStringKeys` in `Objects/dictobject.c`. It reads one
resident at a time through the [dictionary cursor](dict-cursor.md).
Each key is live when its class flag is checked. The loop stops on the
first rejection. Its rank counts live pairs, so deleted positions cost
no extra iterations. A table already known to contain only Unicode keys
can use the pure acceptance theorem directly.

`Iris/GraphKeywords.v` supplies an implementation over the graph and
proves the shared `generic_keyword_spec`. It uses a class-indexed Unicode
flag supplied by the runtime. The example marks both the string class
and a subclass. The closed profile reserves one live exception for each
failure case, with no allocation failure or callback during reporting.
The general API relation still permits effects in error construction.

`Iris/DictionaryBootstrap.v` imports a checked heap, payload maps and a
list of independent caller roots. In `Iris/KeywordScenario.v` the same
dictionary first passes, then fails after a non-string key is inserted.
The caller takes the error as its own reference, deletes the key, verifies
the dictionary again and triggers the other exception by validating the
key itself. Both exception references are live at the end.

`examples/dict_walk/Keywords.v` specializes the translated C client to the
same verdict. The native regression also checks a dictionary subclass, a
string subclass that raises on unexpected hashing or conversion, and an
object whose Python `__class__` property reports `str`.
