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
