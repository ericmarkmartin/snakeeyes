# Frames and tracebacks

These contracts use CPython 3.13.15 `Objects/frameobject.c` and
`Python/traceback.c`. A frame observation requires a complete, live
frame. `PyFrame_GetCode` returns a strong reference to its code.
`PyFrame_GetLineNumber` returns the current line, which can be −1.
Both preserve any pending exception. Internal line caches are outside
the logical frame view.

## Attaching a node

`PyTraceBack_Here` requires a pending exception. On success it returns
zero and leaves that same exception pending. Its new traceback head
stores the frame and current instruction offset and links to the
previous head. The line for later printing can be derived from the
saved offset even if the frame advances.

On failure the operation returns −1 and the allocation error becomes
pending. The original exception is installed as its context. The
context guarantee is at the moment of replacement, before releasing
any previous context can run finalizers. The proof uses the same
replacement relation as the exception field contracts.

In `examples/traceback`, `client_capture` attaches a frame and takes the
resulting exception as a strong reference. Its proof distinguishes
both outcomes. The corollary for an infallible allocation recovers the
original exception with the new head and a clear indicator.

## Printing

`PyTraceBack_Print` with a NULL traceback returns zero before inspecting
the stream. A non-NULL traceback must be valid, and the binding's
`retained` condition ensures nodes in active use survive callbacks.
`Runtime/TracePrinting.v` uses the current `sys.tracebacklimit`, with
1000 as the default for missing or non-integer limits. Positive overflow
saturates at the binding's `LONG_MAX`. A nonpositive limit suppresses
all output.

The header is written before measuring depth. The first traversal
selects the final frames allowed by the limit. During printing, the
next pointer is read after the current frame's callbacks, so a writer
can shorten the chain. Repetition uses filename and function name
identity together with a known equal line number. The fourth and
subsequent consecutive copies are summarized at the end of their run.

The model supplies formatting and source display effects. Header and
frame writes use the file-object contracts. Ordinary source-display
errors are cleared. A keyboard interrupt propagates, as do failures
writing frame headers or polling signals. The native tests exercise
these cases with a suspended generator frame and custom streams.
