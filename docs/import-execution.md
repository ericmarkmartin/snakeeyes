# Executing code in a module

The four `PyImport_ExecCodeModule*` contracts use the initialized-interpreter
profile and combine the [module cache](import-cache.md) with
[code evaluation](evaluation.md). The caller supplies a code object without
free variables. Positional argument binding can still raise an exception.

| Entry | Inputs after the module name and code |
| --- | --- |
| `PyImport_ExecCodeModule` | No paths |
| `PyImport_ExecCodeModuleEx` | Optional source path |
| `PyImport_ExecCodeModuleWithPathnames` | Optional source and compiled paths |
| `PyImport_ExecCodeModuleObject` | Optional source and compiled path objects |

The three byte-oriented entries decode the module name as UTF-8, then
decode the compiled and source paths with the filesystem codec. If only a
compiled path was supplied the implementation asks
`_bootstrap_external._get_sourcefile` to infer the source. This inference
may fail and have its exception cleared. A missing source at the object
entry selects the code object's filename. The native suite checks these
paths, including a filesystem byte sequence invalid as UTF-8.

## Effects on the cache

The rules follow `module_dict_for_exec`, `PyImport_ExecCodeModuleObject`,
`exec_code_in_module` and `remove_module` in CPython 3.13.15
`Python/import.c`. The runtime obtains or creates the module and reuses
its dictionary. A missing `__builtins__` entry is filled from the current
frame or interpreter. Importlib fixes the metadata before execution. The
same dictionary supplies globals and locals.

Failure during the builtins check or execution triggers removal, even
when the entry predated the call. Removal can fail and chain an exception.
In this implementation importlib metadata fixup failure only drops the
retained dictionary. The native tests verify that the entry survives a
raising `_fix_up_module` hook. This distinction limits the general removal
description in `Doc/c-api/import.rst`.

After successful execution, the return value from evaluation is released
and the name is looked up again. The `returns_cached` lemma traces the
strong result to this final lookup. Module code can replace itself with
another object. If it deletes its entry, the missing-module error path
runs. The result is never assumed to be a module merely because the call
succeeded.

## A compile-and-publish client

`wp_publish` verifies a generated C client using `Py_CompileString` with
`Py_file_input`, followed by `PyImport_ExecCodeModule` and `Py_DecRef`.
It supplies the same input string as the compiler filename and module
name. The reusable `run_compiled` rule transfers both string fractions
to the continuation, then releases the temporary code with any evaluation
exception pending. A compilation error bypasses module execution.
The native test covers both branches and checks that publication reuses
an existing module's dictionary.


## Removal with an exception already pending

[OnFailure](../theories/Runtime/OnFailure.v) exposes the successful
result and its world unchanged. On an error it runs the handler in the
world left by the failed action. The [Iris rule](../theories/Iris/OnFailure.v)
loans the handler only the input field it needs and recovers the complete
input on either exit. The original definitions in
[ImportExecution](../theories/Runtime/ImportExecution.v) are compatible
with this shared rule.

CPython's `remove_module` takes the current exception out of the
indicator before it selects the interpreter's current modules table.
[ModuleRemoval](../theories/Runtime/ModuleRemoval.v) proves equivalence
to the public deletion and recovery relations. On an exact dictionary,
an absent key is harmless, while a `KeyError` raised by hashing the key
is a failure. On the mapping path, `KeyError` and its subclasses mean
absence. The [status filter](../theories/Iris/StatusFilter.v) reuses
ordinary optional lookup's error test and clearing protocol, including
changes to the world during clearing.

When deletion succeeds, `_PyErr_ChainExceptions1` in `Python/errors.c`
restores the original exception. If deletion raises, it sets the
original as the context of the newer error. The
[counted recovery rule](../theories/Iris/CountedRecovery.v) moves one
occurrence from the pending slot to an independently held root. Both
this occurrence and a second pending exception can be live at once.
[The staged rules](../theories/Iris/RecoverySteps.v) expose that point
to client proofs. On either exit, finishing consumes the saved occurrence
and keeps each caller occurrence intact.

[RemovalScene](../theories/Runtime/RemovalScene.v) and
[RemovalExample](../theories/Iris/RemovalExample.v) check six schedules
against the registered implementation. The caller already owns both
error objects separately. The interpreter initially holds a second
reference to the evaluation error. The model records context updates in
the callback state and checks exact external root counts against a fixed
pool of live objects. Correct mutation of exception storage, cycle
avoidance and effects inside each deletion callback are separate
implementation obligations.

The [native regression](../examples/import_execution/check_import_execution.py)
arms a string subclass's failing hash during execution. It observes the
new `KeyError`, the original exception through `__context__`, and the
unremoved module. Another case replaces the entry before raising. The
replacement's finalizer observes a missing key and installs a fresh
entry. Successful removal consequently permits a subsequent cache hit
even while the original exception propagates. The non-dictionary path
is tested in the model because rebinding the Python `sys.modules`
attribute alone does not replace the interpreter's stored table.

## Dictionary ownership and execution

[ModuleNamespace](../theories/Runtime/ModuleNamespace.v) factors
`module_dict_for_exec` into acquisition, dictionary access, builtins
setup and release. Its projection is equivalent to the public
relation. [The Iris proof](../theories/Iris/ModuleNamespace.v) borrows
the dictionary against the module's held root and returns the loan
before dropping that root. Successful setup acquires an independent
dictionary occurrence first. If either the presence check or the write
raises, the removal handler runs with the module still held. The drop
observes the resulting pending exception. An acquisition failure
bypasses this handler.

[NamespaceProgram](../theories/Runtime/NamespaceProgram.v) runs the
existing cache insertion program. Allocation establishes the module's
initial fields. A successful mapping assignment must leave that module
readable in the state after the assignment callback. The
[counted implementation](../theories/Iris/NamespaceProgram.v) assumes a
fixed interpreter table and live pool, and accounts for each caller
occurrence separately. The table contents and callback state can change.
The presence check and write remain primitive dictionary effects. The
public write in particular selects the builtins in the state after
the check. A concrete implementation must justify those effects and the
dictionary loan.

[ModuleEvaluation](../theories/Runtime/ModuleEvaluation.v) projects the
public evaluation and fresh lookup relation. The
[Iris rule](../theories/Iris/ModuleEvaluation.v) uses one dictionary
loan for the Python frame and a retained name for either removal or
lookup. [ModuleRunner](../theories/Iris/ModuleRunner.v) proves exact
root counts for the returned object, or an exception in the indicator.
Releasing the discarded evaluation result can change the table before
the new lookup begins.

The native suite arms a key that collides with `__builtins__` in the
module dictionary. It measures a failed lookup on that dictionary,
then raises either on the initial probe or on the subsequent write.
Both cases remove the existing module and skip evaluation. Another
case preserves an existing builtins dictionary. An expression compiled
in eval mode returns a temporary whose finalizer replaces the cache
entry. The C client returns that replacement.

## Object-form client and graph agreement

[ModuleMetadata](../theories/Runtime/ModuleMetadata.v) selects the
explicit pathname or the code object's filename in the state after
dictionary acquisition. Resolving the external module can run Python.
The [snapshot loan](../theories/Iris/WorldLoan.v) pins the chosen
arguments across that callback. The external module is released on
both exits from `_fix_up_module`. On success the fixup result is also
released before code execution. A failure at either importlib step
releases the dictionary with the exception pending, without calling
the removal handler. The native test temporarily removes the bootstrap
attribute and checks this branch. It also returns a temporary from the
hook and checks that its finalizer has run by the time the code starts.

[ExecProgram](../theories/Runtime/ExecProgram.v) shares the cache,
cleanup and release callbacks across the three stages. The
[Iris implementation](../theories/Iris/ExecProgram.v) accepts four
independent caller loans and a pinned modules table. An absent path
requires no root. A present path requires a root, including when it
aliases another input. The graph run accounts for each occurrence in
the multiset. The C projection checks that absent pointers are null
and present pointers are non-null.

[ExecBinding](../theories/CAPI/ExecBinding.v) proves equivalence to
the original object-form contract when specialized to its public
profile and code-shape check. [ExecExport](../theories/Iris/ExecExport.v)
supplies a logical handle implementation and a generic export rule
for other representations. To obtain the original API specification,
[ExecAgreement](../theories/Runtime/ExecAgreement.v) requires evidence
that the primitive callbacks implement the selected public model,
including frame evaluation and cache operations.

The generated [client proof](../examples/import_execution/Execution.v)
assumes a C entry satisfying the compact counted contract. From the
same initial callback state, the C client and the graph service agree
on the returned object or exception and on the final callback state.
Each caller keeps its own references. Closing the graph outcome can
trigger more callback effects while the C caller retains its result.
This theorem leaves verification of the CPython function body and
a physical implementation of the handle adapters open.

### Checked callback schedules

[ExecScene](../theories/Runtime/ExecScene.v) and
[ExecTrace](../theories/Runtime/ExecTrace.v) compare the runner with
thirteen independently specified results, states and ordered event
lists. These cover fresh allocation, existing builtins, both builtins
failures, deletion replacing the pending exception, external resolution
and fixup failures, evaluation failures with and without reinstatement,
a missing final entry, two finalizer schedules and aliased arguments.
The resolver changes the code object's reported filename. Fixup still
sees the earlier choice.

The [graph example](../theories/Iris/ExecExample.v) starts from the
closed cache fixture and acquires precisely the table, name, code and
present paths. When both paths alias the name, those three caller
occurrences stay live while the reply adds a fourth. The
[client cases](../examples/import_execution/Cases.v) retain the C
outcome while closing the graph result and recovering the initial
ordinary roots. They assume the counted C service only for the fixture's
initial states and code identity.

The native tests distinguish two finalizer timings. An evaluation
result can change the answer before the lookup. Once the lookup owns
its answer, dropping the retained dictionary can run a local object's
finalizer and remove the cache entry without invalidating that answer.
A weak reference also checks that a shared name and pathname survives
removal from the cache and release of the inputs, then becomes
unreachable after the caller releases the returned reference.

## Byte-oriented entries and partial acquisition

[ByteExecution](../theories/Runtime/ByteExecution.v) proves pointwise
equivalence to the original `decode_inputs` and `exec_bytes` relations.
The source path comes first in the C signature. CPython 3.13.15
`PyImport_ExecCodeModuleWithPathnames` in `Python/import.c` decodes
the compiled path first. The error label releases the name, then the
source, then the compiled path, skipping any absent owners.

| Last operation | Decoded temporaries released before return |
| --- | --- |
| Name decoder raises | None |
| Compiled path decoder raises | Name |
| Explicit source decoder raises | Name, then compiled path if present |
| Object call returns or raises | Name, source if present, compiled path if present |

[ExtendLoan](../theories/Iris/ExtendLoan.v) acquires another temporary
while lending the arguments and the previous result to the acquisition.
A failed step retires only the owners already acquired.
[ProductDrop](../theories/Iris/ProductDrop.v) passes the pending exception
and each destructor’s updated state to the next one. The
[ledger proof](../theories/Runtime/ByteLedger.v) counts repeated occurrences
independently, including when the result aliases a temporary.

With only a compiled path, [PathDecode](../theories/Runtime/PathDecode.v)
tries to infer a source. A failed bootstrap lookup leaves no external
module to release. A failing `_get_sourcefile` call releases the external
module with the error still pending. Both paths then clear the error
and proceed without a source. An explicit path propagates its decoding
error. The object call selects the code filename in the state after
dictionary acquisition, so earlier callback effects can affect this
fallback. A successful return of the Python object `None` is a present
argument and takes a different path through the model.

[ByteProgram](../theories/Iris/ByteProgram.v) combines the shared UTF-8
name decoder with filesystem callbacks and the object implementation.
[ByteAgreement](../theories/Runtime/ByteAgreement.v) makes the extra
assumptions for the original public model explicit. The two decoders,
source inference and exception clearing must meet their respective
primitive contracts. A shared bootstrap resolver and release operation
connect both layers.

[FourLoans](../theories/Iris/FourLoans.v) adapts four independently typed
handle loans for both the object and byte entry points. The
[byte export](../theories/Iris/ByteExport.v) includes a logical handle
implementation. The [Caesium specialization](../theories/CAPI/ByteBinding.v)
retains the original arity checks, fractional strings and code-shape
requirement. The [generated client proofs](../examples/import_execution/Bytes.v)
cover all three arities. Given a matching C service, the graph execution
has the same outcome and callback state. Each side keeps its own root
multiset and all initial input loans.

### Byte-call schedules

[ByteScene](../theories/Runtime/ByteScene.v) supplies sixteen callback
schedules for the three byte forms. [ByteTrace](../theories/Runtime/ByteTrace.v)
checks their results, worlds, and ordered histories independently. The
filesystem failure schedules simulate errors such as allocation
failure. The byte sequences chosen for those failures need not be
invalid on a particular host.

The [Iris fixture](../theories/Iris/ByteExample.v) starts with just
two ordinary roots, for the table and the code. The name and paths
are ordinary bytes until decoded. In the shared-string case all three
decoders return the same object. The cleanup consumes three occurrences
and leaves the strong result in the caller’s hands. The
[client theorem](../examples/import_execution/ByteCases.v) `wp_shared`
also accepts a single fractional C string as the source of all three
pointers. It rejoins the entire share, including the terminator, after
the call. The [split and join rules](../theories/CAPI/CStringShares.v)
also support the two-name built-in registration client.

The native test uses a single C buffer for all three strings. On the
pinned interpreter a one-character Latin-1 result can share its cached
identity across the two codecs. Other tests replace the bootstrap
object during inference, observe its release before error clearing,
and verify that failed lookup can repair the attribute used by the
next lookup. An inferred string’s finalizer removes a module from the
table after the object entry has obtained its strong result. A weak
reference checks that the result outlives this removal. When code
instead raises, the finalizer observes that removal has already run
and the caller receives the original error.

## Compiling before import

The [generated client](../examples/import_execution/Proof.v) `client_publish`
compiles the source in module mode. It reuses the filename as the import
name, passing a separate temporary reference to the new code object.
Compilation uses the filesystem decoder. Only after successful compilation
does import interpret the same bytes as UTF-8. The two decodes can disagree.

[ModulePublish](../theories/Runtime/ModulePublish.v) describes that
composition. The [Iris rule](../theories/Iris/PublishBinding.v) returns
both input loans on either exit. If compilation fails, the caller skips
import and has no code to drop. Otherwise it drops the code exactly once
after import, carrying any exception through the release callback. The
[Caesium adapter](../theories/CAPI/PublishBinding.v) obtains module mode
from the full compiler contract and recovers the original client
postcondition. The branch and release steps use the common
[temporary rules](../theories/CAPI/WithTemporary.v).

[PublishProgram](../theories/Iris/PublishProgram.v) connects the
[compiler stages](compilation.md) and the byte executor on one graph.
The [counted proof](../examples/import_execution/Published.v) compares
the result of the generated C client, given services satisfying the
counted contracts, to a graph execution with an independent initial
reference multiset. Both executions have the same callback state and
contribute just the successful result or the pending exception. The
graph caller can also drop its result and account for the resulting
world. [PublishAgreement](../theories/Runtime/PublishAgreement.v) gives
the obligations for an implementation targeting the original public
model. They include the post-cleanup certificate for the code object,
the per-stage compiler contracts and all byte import service contracts.
The parser, code generator, codecs and import machinery remain services.

[PublishServices](../theories/Iris/PublishServices.v) also implements
the three individual service contracts with logical handles. The
[compiler](../theories/Iris/CompileExport.v) and importer each resolve
the name independently. A successful compiler result becomes a borrowed
code argument for import. [LogicalTemporary](../theories/Iris/LogicalTemporary.v)
tests the optional handle, skips both remaining calls on failure and
keeps the import result across release on success. Each constituent
binding has a realization proof. This gives a terminating logical
implementation without a termination assumption about arbitrary C code.

[PublishExport](../theories/Iris/PublishExport.v) proves the actual
returned handle and the final multiset, then uses
[RegisteredHandle](../theories/Iris/RegisteredHandle.v) to hide the
multiset behind the public state. This path exercises publication,
resolution and release between the two calls. It implements the same
contract as the direct graph program. Linking the generated client to
physical CPython functions still requires proofs of those C services.

### Publication traces

[Twelve schedules](../theories/Runtime/PublishScene.v) exercise partial
construction, two different decodes of the same bytes and callbacks that
change the module table. [PublishTrace](../theories/Runtime/PublishTrace.v)
checks their complete event histories. Failure to allocate the arena
releases just the filename. Rejection by an audit callback first frees
the arena, then releases the filename. The callback's module insertion
survives, as import has never begun. A later failure decoding the UTF-8
name releases the issued code with that failure still pending.

The [graph fixture](../theories/Iris/PublishExample.v) starts with one
caller occurrence for the interpreter table. It exercises all three
individual services and can drop its result to return to that initial
multiset. [PublishCases](../examples/import_execution/PublishCases.v)
checks matching outcomes for the generated client under its C service
contracts, including one fraction used for both source and name.

In the self-return case, module code replaces its cache entry with its
own code object. The importer takes a strong result. A namespace finalizer
removes the cache entry before the client releases its temporary. The
caller still owns the result, even though the two references designate
the same object.

The [native test](../examples/import_execution/check_import_execution.py)
uses a compile audit hook, namespace finalizers and weak references to
observe these orderings on the pinned interpreter. It also checks that
the code can die on the client's release, or stay alive through a
traceback after an evaluation error. A release in the abstract history
records a reference being dropped. The counted model covers service
loans and the exception indicator. Traceback edges and exactly when a
weak observer runs are external callback behavior. The test runs in
its own process and disables its audit hook after these cases.
