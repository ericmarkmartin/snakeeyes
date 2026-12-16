From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ByteArrayConcatFrame
  BytesConcatFrame BytesConcatClear.

Local Open Scope string_scope.

Section InPlace.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ip_temps s :=
    (bc_temps (bc_null s) ∗ bc_temps (bc_failed s) ∗ bc_temps (bc_error s) ∗
      bc_temps (bc_set s) ∗ bc_result s ↦|void*|)%I.

  Definition ip_args s pv :=
    (pointer_word (bc_left s) pv ∗ bc_right s ↦|void*| ∗ ip_temps s)%I.

  Definition ip_waiting s pv := (ip_args s pv ∗ bc_oldsize s ↦|it_layout i64|)%I.
  Definition ip_saved s pv (n : nat) :=
    (ip_args s pv ∗ integer_field (bc_oldsize s) i64 (Z.of_nat n))%I.

  Lemma ip_open s :
    bc_locals s -∗ ip_temps s ∗ bc_oldsize s ↦|it_layout i64| ∗ view_space (bc_view s).
  Proof. iIntros "(Hu & Hv & Hk & Hj & Hr & Hn & Hb)". by iFrame. Qed.

  Lemma ip_forget s pv n :
    ip_saved s pv n -∗ ip_waiting s pv.
  Proof. iIntros "[$ Hn]". by iApply (forget_integer with "Hn"). Qed.

  Lemma ip_close s pv :
    ip_waiting s pv -∗ view_space (bc_view s) -∗
    pointer_word (bc_left s) pv ∗ bc_right s ↦|void*| ∗ bc_locals s.
  Proof. iIntros "[($ & $ & Hu & Hv & Hk & Hj & Hr) Hn] Hb". by iFrame. Qed.

  (* The failing buffer or diagnostic callback can change the slot.
     Py_CLEAR always reloads the object to release from its address. *)
  Definition ip_clear e view pv Φ :=
    (view_space view ∗ ∃ p, pointer_word pv p ∗ bc_clear e pv p Φ)%I.

  Definition ip_release e view (Q : iProp Σ) :=
    (WP call_ptr (ac_release (bc_buffers e)) view {{ _, view_space view ∗ Q }})%I.

  Definition ip_error e view pv Φ :=
    ip_release e view (∃ p, pointer_word pv p ∗ bc_clear e pv p Φ)%I.

  Lemma wps_ip_clear e s phase pv Φ :
    ip_waiting s pv -∗ ip_clear e (bc_view s) pv Φ -∗
    WPs Goto (bc_clear_pc phase) {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hw [Hview (%p & Hp & Hclear)]".
    iDestruct (ip_close with "Hw Hview") as "(Ha & Hb & Hs)".
    by iApply (wps_bc_clear with "Ha Hb Hs Hp Hclear").
  Qed.

  Lemma wps_ip_error e s pv n Φ :
    ip_saved s pv n -∗ ip_error e (bc_view s) pv Φ -∗
    WPs Goto "error" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hs Hrelease". bc_jump. wps_bind.
    iApply (wp_wand with "Hrelease"). iIntros (r) "Hclear".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (ip_forget with "Hs") as "Hw".
    by iApply (wps_ip_clear _ _ BCResizeFailure with "Hw Hclear").
  Qed.

  Lemma wps_ip_done e s pv n Φ :
    ip_saved s pv n -∗ ip_release e (bc_view s) (Φ VOID) -∗
    WPs (expr: call_ptr (ac_release (bc_buffers e)) (bc_view s); Return VOID)
      {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hs Hrelease". wps_bind.
    iApply (wp_wand with "Hrelease"). iIntros (r) "[Hview Hr]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (ip_forget with "Hs") as "Hw".
    iDestruct (ip_close with "Hw Hview") as "(Ha & Hb & Hs)".
    iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha". by iFrame.
  Qed.
End InPlace.
