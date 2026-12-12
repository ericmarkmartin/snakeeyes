From SnakeEyes.Runtime Require Import Result.

Inductive dict_policy := Checked | Suppress.

(* The storage lookup distinguishes an absent key from all exceptions,
   including a KeyError raised by user code during hashing or comparison. *)
Record dict_model (W O E : Type) := {
  dictionary : W -> O -> Prop;
  lookup_value : O -> O -> W -> api_result (option O) E -> W -> Prop;
  suppress_error : E -> W -> W -> Prop
}.
Arguments dictionary {W O E} _.
Arguments lookup_value {W O E} _.
Arguments suppress_error {W O E} _.

Section Dictionary.
  Context {W O E : Type}.
  Variable model : dict_model W O E.
  Variable policy : dict_policy.
  Variable obj key : O.
  Variable w : W.

  Inductive dict_get : api_result (option O) E -> W -> Prop :=
  | FoundOrAbsent item after : lookup_value model obj key w (Returned item) after ->
      dict_get (Returned item) after
  | CheckedError e after : policy = Checked -> lookup_value model obj key w (Raised e) after ->
      dict_get (Raised e) after
  | Suppressed e mid after : policy = Suppress -> lookup_value model obj key w (Raised e) mid ->
      suppress_error model e mid after -> dict_get (Returned None) after.

  Lemma checked_lookup out after :
    policy = Checked -> dict_get out after <-> lookup_value model obj key w out after.
  Proof.
    intros H. split.
    - intros Hget. inversion Hget; subst; congruence.
    - destruct out; eauto using FoundOrAbsent, CheckedError.
  Qed.
End Dictionary.
