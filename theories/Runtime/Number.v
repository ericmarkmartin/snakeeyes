From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Dispatch Ssize.
Local Open Scope Z_scope.

Inductive unary_number := Positive | Negative | Absolute | Invert.

(* For exact integer handlers these are the mathematical payloads on
   success. The object returned by an arbitrary numeric slot is unrestricted. *)
Definition integer_unary op (n : Z) :=
  match op with
  | Positive => n
  | Negative => -n
  | Absolute => Z.abs n
  | Invert => Z.lnot n
  end.

(* Py_hash_t has the range of Py_ssize_t, with -1 reserved for errors.
   Handlers supply the result after conversion of the Python return value. *)
Record hash_value (m : Z) := {
  hash_signed : py_ssize_t m;
  hash_valid : ssize_value hash_signed <> -1
}.

Arguments hash_signed {m} _.
Definition hash_Z {m} (h : hash_value m) := ssize_value (hash_signed h).

Lemma hash_error_iff {m E} (out : api_result (hash_value m) E) r err :
  encode_result hash_Z (-1) out = (r, err) ->
  (r = -1 <-> exists e, err = Some e).
Proof.
  destruct out as [[n Hvalid]|e]; simpl; intros Heq; inversion Heq; subst.
  - split; [contradiction | intros [? H]; discriminate].
  - split; eauto.
Qed.
