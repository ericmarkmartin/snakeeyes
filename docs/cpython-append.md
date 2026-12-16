# Append and release

`AppendDelCode.v` extracts `PyBytes_ConcatAndDel` from
`Objects/bytesobject.c` and `PyUnicode_AppendAndDel` from
`Objects/unicodeobject.c` in CPython 3.13.15. The `appenddel` generator
checks the signatures of both wrappers and their three callees. It keeps
the two preprocessed bodies intact, including the pointer cast before
`Py_XDECREF`.

## A shared rule

`Iris.AppendDel.run_append_del` composes a non-consuming append with a
nullable release to obtain the consuming operation. It operates on
language-independent bindings. An owned right operand must lend a live
argument until the first call returns. That operation can skip the
append, replace or clear the destination or leave an exception pending.
The wrapper still releases the right operand using the intermediate
world and its actual pending indicator.

A release may execute a finalizer. `append_stability` requires the
contents of a surviving result to remain valid across that release.
The proof can use the resulting runtime and the retained slot to
establish this condition. A NULL operand or absent result needs no
stability premise for that path. `append_stable_identity` gives a
sufficient rule for profiles whose release relation leaves the world
unchanged.

## CPython instantiation

`AppendDelBody.ad_entry` identifies the shared instruction sequence
after substituting the generated local names. `wp_append_and_del`
obtains `CAPI.StringMutation.append_api` in consuming mode from the
corresponding keeping operation and nullable decrement. The proof
preserves the source ABI's NULL handling and the possibility that
both inputs denote the same object.

`AppendDelClients.wp_counted_append_del` uses the extracted
`Py_XDECREF`, `Py_DECREF` and the checked immortal-bit helper.
`wp_client_append_del` links both generated clients in
`examples/string_mutation`. `wp_client_append_copy` also supplies
`Py_NewRef`, its inline helper and `Py_INCREF`, proving that a caller
can retain its original right operand on success and failure.

The counted results assume the keeping operation's contract, a
reversible receiver loan, stability and access to physical counts.
The release continuation covers the last-reference deallocator.
The retaining client additionally needs count access for its increment.
The wrappers impose no global ban on side effects during cleanup.
