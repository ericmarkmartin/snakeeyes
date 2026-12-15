From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract StatusOutput.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.CAPI Require Import Reference Binding Output Ternary Keyed Lookup.

Section Output.
  Context `{!refinedcG Σ} {A R O : Type}.
  Variable call : A -> loc -> expr.
  Variable owns : loc -> O -> iProp Σ.
  Variable status : R -> Z.
  Variable item : R -> option O.

  (* Keep the uninitialized slot, integer width, pointer representation
     and writeback in the C binding. Only the status and stored value
     are visible to the language-independent decoder. *)
  Definition status_slot : binding Σ A (Z * val).
  Proof.
    refine {| run := λ args Φ, (∀ slot, slot ↦|void*| -∗
      WP call args slot {{ v, ∃ z (ptr : loc), ⌜val_to_Z v i32 = Some z⌝ ∗
        slot ↦ val_of_loc ptr ∗ Φ (z,val_of_loc ptr) }})%I |}.
    iIntros (args Φ Ψ) "H Hk". iIntros (slot) "Hslot".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (z ptr Hz) "[Hs H]". iExists z, ptr. iSplit; first done.
    iFrame "Hs". by iApply "Hk".
  Defined.

  Lemma reference_output_equiv args Φ :
    run (reference_output owns status item call) args Φ ⊣⊢
    run (status_output pointer_value owns status item status_slot) args Φ.
  Proof.
    iSplit; iIntros "H"; iIntros (slot) "Hslot";
      iApply (wp_wand with "(H Hslot)"); iIntros (v) "H".
    - iDestruct "H" as (out ptr Hz) "(Hs & Hptr & H)".
      iExists (status out), ptr. iSplit; first done. iFrame "Hs".
      iExists out. iSplit; first done. iFrame "H". by rewrite -optional_ref_equiv.
    - iDestruct "H" as (z ptr Hz) "[Hs H]".
      iDestruct "H" as (out He) "[Hptr H]". simpl in He. subst z.
      iExists out, ptr. iSplit; first done. iFrame "Hs H". by rewrite optional_ref_equiv.
  Qed.
End Output.

Section Lookup.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.

  Theorem optional_status_equiv kind api :
    optional_spec model runtime receiver owned unicode kind api ⊣⊢
    Iris.Lookup.optional_spec model runtime receiver unicode kind
      (status_output pointer_value owned optional_status (λ out, (encode_result id None out).1)
        (status_slot (λ a : loc * loc, call_three api a.1 (val_of_loc a.2)))).
  Proof.
    rewrite optional_spec_equiv. iSplit; iIntros "#H !>" (p q x k w Hvalid) "Hp Hq Hw";
      iPoseProof ("H" with "[//] Hp Hq Hw") as "Hcall".
    - iEval (rewrite /Iris.Effects.run_effect /optional_entry reference_output_equiv) in "Hcall".
      iExact "Hcall".
    - rewrite /Iris.Effects.run_effect /optional_entry reference_output_equiv.
      iExact "Hcall".
  Qed.
End Lookup.
