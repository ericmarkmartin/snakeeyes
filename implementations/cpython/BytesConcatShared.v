From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen BytesConcatFrame BytesConcatTemps.

Local Open Scope string_scope.

Section Shared.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Py_SETREF reads *pv only after bytes_concat returns. Its saved
     object may have changed during the two buffer callbacks. *)
  Definition bc_replace e pv Φ v :=
    (∃ old r, ⌜v = val_of_loc r⌝ ∗ pointer_word pv old ∗
      (pointer_word pv r -∗ WP call_ptr (bc_dec e) old {{ _, Φ VOID }}))%I.

  Definition bc_shared e pv p q Φ :=
    (pointer_word pv p -∗ WP call_pair (bc_concat e) p q {{ bc_replace e pv Φ }})%I.

  Lemma wps_bc_replace e s pv q v Φ :
    pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗ bc_locals s -∗
    bc_replace e pv Φ v -∗
    WPs (Val (bc_result s) <-{PtrOp} Val v; Goto "#25") {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Ha Hb (H0 & H1 & H2 & Ht & Hr & Hsize & Hview) (%old & %r & -> & Hp & Hcall)".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
    iIntros (Hr) "Hr". bc_jump.
    iApply (wps_bc_save with "Ha Hp Ht"). iIntros "Ha Hp Hd Ho".
    wps_bind. iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr".
    iApply (wps_bc_change _ _ _ _ _ (Φ VOID) with "Hp Hd Ho Hcall").
    iIntros "Ht Hpost". bc_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    bc_jump. iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hb") as "Hb".
    by iFrame.
  Qed.

  Lemma wps_bc_shared e s pv p q Φ :
    pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗ bc_locals s -∗
    pointer_word pv p -∗ bc_shared e pv p q Φ -∗
    WPs Goto "#23" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hs Hp Hcall". bc_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hcall Hp)"). iIntros (v) "Hreplace".
    by iApply (wps_bc_replace with "Ha Hb Hs Hreplace").
  Qed.
End Shared.
