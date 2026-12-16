From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract BindingScope.
From SnakeEyes.CAPI Require Import Binding ObjectCall.

(* The ordinary Caesium WP admits ghost updates before the call and
   after the result is observed. The ABI witness and, where present,
   the returned reference remain part of the postcondition. *)
Section Calls.
  Context `{!refinedcG Σ} {A : Type}.
  Variable call : A -> expr.

  Theorem caesium_scope {B} (encodes : val -> B -> Prop) :
    absorbs_updates (caesium_binding call encodes).
  Proof.
    intros a Φ. iSplit; last by iApply lift_scope.
    iIntros "H". iMod "H". iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "Hv". iDestruct "Hv" as (out) "[He Hout]".
    iMod "Hout". iModIntro. iExists out. by iFrame.
  Qed.

  Theorem projected_scope {B} (project : val -> B) :
    absorbs_updates (projected_binding call project).
  Proof.
    intros a Φ. iSplit; last by iApply lift_scope.
    iIntros "H". iMod "H". iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "H". by iMod "H".
  Qed.

  Theorem object_scope {O E} (owns : loc -> O -> iProp Σ) :
    absorbs_updates (object_binding (E:=E) owns call).
  Proof. by apply owned_scope, projected_scope. Qed.
End Calls.
