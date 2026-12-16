From SnakeEyes.Runtime Require Import Effects Text DecimalChars.

(* PyBytes and PyByteArray take the same route once a stable size and
   spelling are available. Exporter means PyObject_GetBuffer is tried,
   with a possible error even for objects lacking a buffer interface. *)
Inductive surface :=
| Characters (ascii : bool) (original : text)
| Binary (data : text)
| Exporter.

Definition shape (k : surface) :=
  match k with
  | Characters ascii s => Some (ascii,s)
  | Binary s => Some (true,s)
  | Exporter => None
  end.

(* Retain the original ASCII object or allocate a converted copy.
   The parser chooses when this extra reference can be released. *)
Definition prepare_ascii {W O E} (make : O -> text -> effect W O E) x (ascii : bool) data :=
  if ascii then succeed x else make x (transform data).
