# Implementing graph callbacks for a list subclass

[GraphSlots](../examples/length/GraphSlots.v) supplies the method
contracts used by [graph dispatch](graph-dispatch.md). In this profile
a list subclass installs the generated self-appending sequence method
and inherits the ordinary mapping length. It may also supply the
generated Boolean method.

| Selected operation | Verified body | Success |
| --- | --- | --- |
| Exact list length | CPython `list_length` | Stored count |
| Exact tuple length | CPython `tuplelength` | Stored count |
| Inherited mapping length | The same `list_length` | Stored count |
| Subclass sequence length | `client_append_box_length` | Append self, return 7 |
| Subclass Boolean | `client_append_box_truth` | Append self, return 0 |

The list read uses [the mutable size-cell proof](../implementations/cpython/ListLength.v).
A field loan opens the current count and provides a way to restore the
receiver and runtime. The reader returns the full writable cell before
a callback can append. The tuple read uses the immutable field rule.
The generated methods share one contract for `PyList_Append(self, self)`.

[GraphCallbacks](../examples/length/GraphCallbacks.v) links the
installation to three generated clients and a matching Palladium run.

* `wp_inherited` starts with a nonempty inherited mapping. Its length
  makes the condition true, and object size selects the subclass
  sequence method. Two transitions lead to either seven or an error.
* `wp_status` uses the Boolean method. It appends and returns false
  on success. On failure it raises during truth evaluation. Neither
  path needs size dispatch or a diagnostic service.
* `wp_choose` retains the left operand for AND or the right for OR
  after a successful false test. A failed test returns a null pointer.
  Either selection can use a single borrowed root for aliased arguments.

The reusable contract assumes table and field access, installed code
entries and a self-append service meeting the chosen growth policy.
That policy can specify refusal, for example to exercise errors in
[the four-entry profile](graph-conditions.md). The proof makes no
claim that CPython's allocator enforces such a bound. The native
`AppendBox` and `TruthBox` fixtures exercise both installations in
[the length checks](../examples/length/check_length.py).
