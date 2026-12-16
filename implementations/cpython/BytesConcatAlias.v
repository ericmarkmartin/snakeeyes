From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen ReferenceCode ReferenceWrappers
  Retain ByteArrayConcatFrame ByteArrayConcatRelease ByteArrayConcatDone
  BytesConcatFrame BytesConcatPair BytesConcatDone BytesConcatEmpty.

Local Open Scope string_scope.

Section Alias.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (copy : iProp Σ).

  Definition bc_alias e s x Φ :=
    (∃ inc, fntbl_entry (bc_inc e) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF ∗
      can_retain x (ac_done (bc_buffers e) s (Φ (val_of_loc x))))%I.

  (* If both buffers are empty and both operands have exact type bytes,
     the first test wins and the right reference is retained. *)
  Definition bc_choose e s p q Φ copy :=
    bc_empty_test e (ac_va s) q (bc_alias e s q Φ)
      (bc_empty_test e (ac_vb s) p (bc_alias e s p Φ) copy).

  Lemma wps_bc_alias e s a x Φ :
    pointer_word a x -∗ (a ↦|void*| -∗ ac_a s ↦|void*| ∗ ac_b s ↦|void*|) -∗
    pointer_word (ac_result s) NULL_loc -∗ bc_alias e s x Φ -∗
    WPs (Val (ac_result s) <-{PtrOp} Call (Val (bc_inc e))
      [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))]; Goto "done")
      {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hback Hd (%inc & Hhelper & Hinc & Hretain)".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor a x) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (forget_word with "Ha") as "Ha". iDestruct ("Hback" with "Ha") as "[Ha Hb]".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc x) with "Hhelper").
    iPoseProof (wp_retain with "Hinc Hretain") as "Hdo".
    iApply (wp_wand with "Hdo"). iIntros (r) "Hdone".
    iPoseProof (forget_word with "Hd") as "Hd".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". iApply (wps_bc_done _ _ (val_of_loc x) with "[Ha Hb Hd] Hdone").
    iFrame. iPureIntro. split; first done. by rewrite val_to_of_loc.
  Qed.

  Lemma wps_bc_choose e s p q Φ copy :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗ bc_choose e s p q Φ copy -∗
    (pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
      pointer_word (ac_result s) NULL_loc -∗ copy -∗
      WPs Goto "#3" {{ bc_copy_blocks e s, ac_post s Φ }}) -∗
    WPs Goto "#21" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Hchoice Hcopy". bc_copy_jump. bc_copy_jump. wps_bind.
    iApply (wp_bc_empty with "Hb Hchoice"). iIntros (keep v Hv) "Hb Hsecond".
    iApply wps_if; first exact Hv. destruct keep.
    - bc_copy_jump. iApply (wps_bc_alias with "Hb [Ha] Hd Hsecond").
      iIntros "Hb". iPoseProof (forget_word with "Ha") as "Ha". by iFrame.
    - bc_copy_jump. bc_copy_jump. wps_bind.
      iApply (wp_bc_empty with "Ha Hsecond"). iIntros (keep u Hu) "Ha Hchosen".
      iApply wps_if; first exact Hu. destruct keep.
      + bc_copy_jump. iApply (wps_bc_alias with "Ha [Hb] Hd Hchosen").
        iIntros "Ha". iPoseProof (forget_word with "Hb") as "Hb". by iFrame.
      + bc_copy_jump. by iApply ("Hcopy" with "Ha Hb Hd Hchosen").
  Qed.
End Alias.
