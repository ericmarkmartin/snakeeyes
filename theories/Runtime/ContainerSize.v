From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Length Result Effects.

(* Size of the built-in payload, including the payload of a subclass.
   Lists, tuples, dictionaries and sets count entries. Bytes and bytearrays
   count octets (including NULs), and Unicode counts code points. *)
Inductive container_kind :=
| ListItems | TupleItems | BytesOctets | UnicodePoints
| DictEntries | SetEntries | ByteArrayOctets.

(* Some n witnesses membership in this family and the current payload size.
   A binding can derive this view from its richer model of container contents. *)
Definition container_view (World Object : Type) m :=
  container_kind -> World -> Object -> option (length_value m).

Section Payload.
  Context {W O E : Type} {maximum : Z}.
  Variable view : container_view W O maximum.
  Variable kind : container_kind.
  Variable first : O -> effect W (length_value maximum) E.

  (* The protocol call may execute a subclass override. The direct read
     requires valid payload storage only after a successful return. *)
  Definition readable_after x w :=
    forall n after, first x w (Returned n) after ->
      exists length, view kind after x = Some length.

  Definition size_then_payload (x : O) : effect W (length_value maximum) E :=
    fun w out after =>
      match out with
      | Returned length => (exists n, first x w (Returned n) after) /\
                           view kind after x = Some length
      | Raised e => first x w (Raised e) after
      end.
End Payload.
