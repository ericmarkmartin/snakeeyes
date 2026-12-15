# Unary number methods and changing receivers

`Runtime/MethodNumber.v` instantiates the number slots for
`PyNumber_Positive`, `PyNumber_Negative`, `PyNumber_Absolute` and
`PyNumber_Invert`. The implementation proof in `Iris/MethodNumber.v`
uses `Iris/RootedSlot.v` to retain ownership of returned results during
dispatch. The publication theorem closes the existing
`generic_number_spec` for any compatible argument loan and result
representation. The Caesium transfer remains `number_spec_equiv`.

## Dispatch

For a valid receiver the effective slot determines the operation.
A missing numeric slot uses the unsupported-operand effect. A Python
slot searches the class for its special method and prepares a direct or
bound call target. Binding exceptions propagate. The caller can receive
any object, including Python `None`, the receiver itself, or
`NotImplemented`. In particular, unary dispatch does not initiate a
reflected-operation retry. The target is released after the call,
including when the body raises.

The built-in integer route inspects the stored integer. Unary plus on
an exact integer retains that same object. Absolute value on a
nonnegative exact integer does too. Other integer paths use the exact
integer constructor for their mathematical result. A strict integer
subclass uses the constructor even for unary plus. The constructor
models its own allocation and failure behavior.

The pinned Boolean inversion slot first issues a deprecation warning.
`warning_from_api` connects that operation to the warning protocol for
the supplied category and message at stack level 1. On promotion to an
exception the integer operation is skipped. On success the slot uses
the integer view at the new world. The model requires the surviving
receiver to retain a Boolean value. The primitive protocols for native
methods, integer construction, warning effects and release are still
implementation obligations.

The source references for CPython 3.13.15 are `UNARY_FUNC` in
`Objects/abstract.c`, `SLOT0` and `vectorcall_method` in
`Objects/typeobject.c`, `long_long`, `long_neg`, `long_abs` and
`long_invert` in `Objects/longobject.c`, and `bool_invert` in
`Objects/boolobject.c`.

## A composed client

`client_negate_positive` applies unary plus, calls unary minus on the
result and drops the intermediate reference. Its generated-body proof
in `examples/number/Proof.v` covers a failing first call, a failing
second call, and a successful result that aliases either input.
`examples/number/UnaryCases.v` specializes it to exact integers and
to the graph in `Runtime/UnaryOverride.v`.

In the graph the descriptor for `__pos__` binds a temporary callable.
The callable's **finalizer** installs a new `__neg__` on the class of
the result. The client must dispatch after this release. The trace
distinguishes an alias, a fresh intermediate with a different result,
and a raised exception. The final release retains the second operation's
pending error on that last path.

`examples/number/check_number.py` exercises the same order against
CPython. It also checks identity and reference counts, integer
subclasses, getter exceptions, `NotImplemented`, and Boolean inversion
with both warning display and warning promotion.
