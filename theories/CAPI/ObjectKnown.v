From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Reference ObjectCall.

Section Objects.
  Context `{!refinedcG Σ} {W Hnd A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : Hnd -> A -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable call : Hnd -> expr.
  Variable action : A -> effect W O E.
  Local Notation entry := (unary_spec runtime argument action (object_binding owned call)).

  Lemma wp_object_known p a s out next :
    effect_at (action a) s out next ->
    entry -∗ argument p a -∗ runtime s None -∗
    WP call p {{ v,argument p a ∗ new_ref_result runtime owned out next v }}.
  Proof.
    intros Hknown. rewrite -object_call_equiv. iIntros "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "Hr". by apply Hknown in Hr as [-> ->].
  Qed.

  Lemma wp_object_program p a code s out next :
    implements (action a) code -> code s = (out,next) ->
    entry -∗ argument p a -∗ runtime s None -∗
    WP call p {{ v,argument p a ∗ new_ref_result runtime owned out next v }}.
  Proof.
    intros Hrun Hstep. apply wp_object_known. specialize (Hrun s). by rewrite Hstep in Hrun.
  Qed.
End Objects.
