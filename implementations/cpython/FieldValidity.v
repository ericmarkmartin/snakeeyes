From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SequenceCheck TruthDispatch.

Section Fields.
  Context `{!refinedcG Σ}.

  (* A readable integer occupies at least one byte, so it witnesses
     allocation liveness even when no other type fields are available. *)
  Lemma int_field_valid p sl name it n :
    ⊢ valid_pointer (int_field p sl name it n) p.
  Proof.
    iIntros "!> (#Hb & _ & %q & %v & %Hv & Hv)".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (p at{sl}ₗ name)); first done.
    iApply (heap_mapsto_alive with "Hv"). rewrite (val_to_Z_length _ _ _ Hv).
    by apply Nat.pow_nonzero.
  Qed.

  Lemma ptr_field_valid p sl name v :
    ⊢ valid_pointer (ptr_field p sl name v) p.
  Proof.
    iIntros "!> (#Hb & _ & %q & Hv)".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (p at{sl}ₗ name)); first done.
    iApply (heap_mapsto_alive with "Hv"). by rewrite val_of_loc_n_length.
  Qed.

  Lemma valid_inside (P Q : iProp Σ) p :
    (□ (P -∗ Q)) -∗ valid_pointer Q p -∗ valid_pointer P p.
  Proof. iIntros "#Hopen #Hvalid !> HP". by iApply ("Hvalid" with "(Hopen HP)"). Qed.
End Fields.
