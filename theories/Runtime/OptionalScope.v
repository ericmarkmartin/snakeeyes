From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* An optional strong result has three cases. Only a hit installs a
   scope. Its reference remains live across the body and is consumed
   on both exits with the body's exception state. *)
Section Scope.
  Context {W O A E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable acquire : effect W (option O) E.
  Variable body : O -> effect W A E.
  Variable fallback : A.

  Definition optional_scope : effect W A E :=
    chain acquire (fun found =>
      match found with
      | Some x => cleanup release x (body x)
      | None => succeed fallback
      end).

  Lemma scope_absent w after :
    effect_at acquire w (Returned None) after ->
    effect_at optional_scope w (Returned fallback) after.
  Proof.
    intros Hread. apply (chain_success_at _ _ _ _ _ _ _ Hread).
    by intros out final.
  Qed.

  Lemma scope_failed w e after :
    effect_at acquire w (Raised e) after ->
    effect_at optional_scope w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma scope_present w x first answer done :
    effect_at acquire w (Returned (Some x)) first ->
    effect_at (body x) first answer done ->
    forall out after, optional_scope w out after <->
      out = answer /\ release x (pending answer) done after.
  Proof.
    intros Hread Hbody out after. unfold optional_scope.
    rewrite (chain_at _ _ _ _ _ Hread). split.
    - intros (mid & H & Hdrop). apply Hbody in H as [-> ->]. done.
    - intros [-> Hdrop]. exists done. split; last done. by apply Hbody.
  Qed.

  Lemma scope_present_at w x first answer done next :
    effect_at acquire w (Returned (Some x)) first ->
    effect_at (body x) first answer done ->
    (forall after, release x (pending answer) done after <-> after = next) ->
    effect_at optional_scope w answer next.
  Proof.
    intros Hread Hbody Hdrop out after.
    by rewrite (scope_present _ _ _ _ _ Hread Hbody) Hdrop.
  Qed.
End Scope.
