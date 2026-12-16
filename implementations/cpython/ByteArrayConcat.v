From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary Stack Branch BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatBoth
  ByteArrayConcatError ByteArrayConcatGet.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope string_scope.

Section Concat.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ac_protocol e s p q Φ :=
    ac_visits e s p q (ac_both token e s Φ)
      (ac_diagnostic e p q (ac_done e s (Φ (val_of_loc NULL_loc)))).

  Lemma wps_ac_visit e s p q Φ :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗ ac_protocol e s p q Φ -∗
    WPs (if{IntOp i32, Some "#1"}: ac_either e s then Goto "#14" else Goto "#15")
      {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Hvisit". wps_bind. iApply (wp_ac_either with "Ha Hb Hvisit").
    iIntros (failed) "Ha Hb Hnext". destruct failed.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply (wps_ac_error with "Ha Hb Hd Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply (wps_ac_both with "Ha Hb Hd Hnext").
  Qed.

  Theorem wp_PyByteArray_Concat api e p q Φ :
    fntbl_entry api (ac_body e) -∗
    (∀ s, ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗ ac_protocol e s p q Φ) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hprotocol". iApply (wp_ac_frame with "Hfn").
    iIntros (s) "Ha Hb Hd Hleft Hright". ac_jump.
    wps_bind. iApply (wp_cast_loc _ _ _ _ (val_to_of_loc NULL_loc)). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". iApply (wps_ac_init with "Hleft"). iIntros "Hleft".
    iApply (wps_ac_init with "Hright"). iIntros "Hright".
    iApply (wps_ac_visit with "Ha Hb [$Hd]"); first done.
    by iApply ("Hprotocol" with "Hleft Hright").
  Qed.

  Theorem wp_client_array_concat client api e p q Φ :
    fntbl_entry client (Code.impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗
    (∀ s, ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗ ac_protocol e s p q Φ) -∗
    WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hclient Hfn Hprotocol". iApply (wp_forward_pair with "Hclient").
    by iApply (wp_PyByteArray_Concat with "Hfn Hprotocol").
  Qed.
End Concat.
