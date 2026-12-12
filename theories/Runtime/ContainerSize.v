From SnakeEyes.Runtime Require Import Length.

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
