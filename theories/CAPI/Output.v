From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Reference.

Lemma ptr_layout v (p : loc) :
  val_to_loc v = Some p -> has_layout_val v void* /\ mem_cast_id v PtrOp.
Proof.
  intros Hv. split; first by apply val_to_loc_length; eauto.
  by intros st; rewrite /mem_cast /= Hv.
Qed.

Section ReferenceOutput.
  Context `{!refinedcG Σ}.
  Context {Arg R O : Type}.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable status : R -> Z.
  Variable item : R -> option O.
  Variable call : Arg -> loc -> expr.

  (* Some status-returning operations initialize the reference output
     on every path, including failure. Choose a fresh writable slot at
     the boundary. Its contents on entry need not be initialized. *)
  Definition reference_output : binding Σ Arg R.
  Proof.
    refine {| run := λ args Φ, (∀ slot, slot ↦|void*| -∗
      WP call args slot {{ v, ∃ out (p : loc), ⌜val_to_Z v i32 = Some (status out)⌝ ∗
        slot ↦ val_of_loc p ∗ optional_ref owned_ref (item out) (val_of_loc p) ∗ Φ out }})%I |}.
    iIntros (args Φ Ψ) "Hcall Hk". iIntros (slot) "Hslot".
    iApply (wp_wand with "(Hcall Hslot)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out p) "(Hz & Hslot & Hp & Hout)".
    iExists out, p. iFrame. iApply ("Hk" with "Hout").
  Defined.
End ReferenceOutput.
