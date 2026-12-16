From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatError ByteArrayConcatGet
  BytesConcatFrame BytesConcatPair BytesConcatDone BytesConcatAlias BytesConcatBoth.

Local Open Scope string_scope.

Section Concat.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bc_protocol e s p q Φ :=
    ac_visits (bc_buffers e) s p q (bc_choose e s p q Φ (bc_combined e s Φ))
      (ac_diagnostic (bc_buffers e) p q (ac_done (bc_buffers e) s (Φ (val_of_loc NULL_loc)))).

  Lemma wps_bc_visit e s p q Φ :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗ bc_protocol e s p q Φ -∗
    WPs (if{IntOp i32, Some "#1"}: ac_either (bc_buffers e) s then Goto "#20" else Goto "#21")
      {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Hvisit". wps_bind. iApply (wp_ac_either with "Ha Hb Hvisit").
    iIntros (failed) "Ha Hb Hnext". destruct failed.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply (wps_bc_error with "Ha Hb Hd Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. iApply (wps_bc_choose with "Ha Hb Hd Hnext").
      iIntros "Ha Hb Hd Hboth". by iApply (wps_bc_combined with "Ha Hb Hd Hboth").
  Qed.

  Theorem wp_bytes_concat api e p q Φ :
    fntbl_entry api (bc_copy_body e) -∗
    (∀ s, ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗ bc_protocol e s p q Φ) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hprotocol". iApply (wp_bc_copy_frame with "Hfn").
    iIntros (s) "Ha Hb Hd Hleft Hright". bc_copy_jump.
    wps_bind. iApply (wp_cast_loc _ _ _ _ (val_to_of_loc NULL_loc)). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". iApply (wps_ac_init with "Hleft"). iIntros "Hleft".
    iApply (wps_ac_init with "Hright"). iIntros "Hright".
    iApply (wps_bc_visit with "Ha Hb [$Hd]"); first done.
    by iApply ("Hprotocol" with "Hleft Hright").
  Qed.
End Concat.
