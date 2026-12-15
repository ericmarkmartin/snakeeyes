From Stdlib Require Import ssreflect Setoid.
From SnakeEyes.Runtime Require Import Result Effects.

(* Exact behavior at a single world. No totality or determinacy at
   other entry states is needed, including for reentrant callbacks. *)
Definition effect_at {W A E} (action : effect W A E) w answer next :=
  forall out after, action w out after <-> out = answer /\ after = next.

Section Traces.
  Context {W A B O E : Type}.
  Variable action : effect W A E.
  Variable follow : A -> effect W B E.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma chain_at value w mid :
    effect_at action w (Returned value) mid ->
    forall out after, chain action follow w out after <-> follow value mid out after.
  Proof.
    intros Hfirst out after. split.
    - intros (r & first & Hrun & Hrest). apply Hfirst in Hrun as [-> ->]. exact Hrest.
    - intros Hrest. exists (Returned value), mid. split; last done. by apply Hfirst.
  Qed.

  Lemma chain_success_at value w mid answer next :
    effect_at action w (Returned value) mid -> effect_at (follow value) mid answer next ->
    effect_at (chain action follow) w answer next.
  Proof.
    intros Hcall Hnext out after. rewrite (chain_at _ _ _ Hcall). apply Hnext.
  Qed.

  Lemma chain_error_at e w mid :
    effect_at action w (Raised e) mid -> effect_at (chain action follow) w (Raised e) mid.
  Proof.
    intros Hfirst out after. split.
    - intros (r & first & Hrun & Hrest). apply Hfirst in Hrun as [-> ->]. exact Hrest.
    - intros [-> ->]. exists (Raised e), mid. split; last done. by apply Hfirst.
  Qed.

  Lemma cleanup_at obj w answer mid next :
    effect_at action w answer mid ->
    (forall after, release obj (pending answer) mid after <-> after = next) ->
    effect_at (cleanup release obj action) w answer next.
  Proof.
    intros Hcall Hdrop out after. split.
    - intros (first & Hrun & Hrelease). apply Hcall in Hrun as [-> ->]. by apply Hdrop in Hrelease.
    - intros [-> ->]. exists mid. split; [by apply Hcall|by apply Hdrop].
  Qed.
End Traces.
