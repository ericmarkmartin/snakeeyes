From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize Unary Indexed Branch.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Creation.
  Context `{!refinedcG Σ}.
  Implicit Types (Err : iProp Σ) (K : loc -> iProp Σ) (Φ : val -> iProp Σ).

  Definition array_created Err K v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ Err) ∨
      ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗ wp_if_precond p ∗ K p)%I.

  Lemma wp_saved_array c v p Φ :
    has_layout_loc c void* -> val_to_loc v = Some p ->
    c ↦ v -∗ (c ↦ v -∗ Φ v) -∗ WP (use{PtrOp} (Val c))%E {{ Φ }}.
  Proof.
    iIntros (Hc Hv) "Hc Hnext".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hc". rewrite Hcast. by iApply "Hnext".
  Qed.

  (* Each caller stores the returned pointer and tests it before
     accessing the object. The failure arm also covers noncanonical
     null encodings. Both arms keep the signed length available. *)
  Lemma wps_array_create a b c new src iv i Err K yes no join blocks Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) -> val_to_Z iv i64 = Some i ->
    a ↦ val_of_loc src -∗ b ↦ iv -∗ c ↦|void*| -∗
    WP call_index new src iv {{ array_created Err K }} -∗
    ((∀ v, ⌜val_to_loc v = Some NULL_loc ∧ has_layout_loc c void*⌝ -∗
       a ↦|void*| -∗ b ↦ iv -∗ c ↦ v -∗ Err -∗ WPs no {{ blocks, Φ }}) ∧
     (∀ p, ⌜p ≠ NULL_loc ∧ has_layout_loc c void*⌝ -∗
       a ↦|void*| -∗ b ↦ iv -∗ c ↦ val_of_loc p -∗ K p -∗ WPs yes {{ blocks, Φ }})) -∗
    WPs (Val c <-{PtrOp} Call (Val new) [@{expr} use{PtrOp} (Val a); use{IntOp i64} (Val b)];
      if{PtrOp, join}: use{PtrOp} (Val c) then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hi) "Ha Hb Hc Hnew Hpaths". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hnew"). iIntros (v) "[[%Hv Herr]|(%p & %Hp & Htest & Hok)]".
    - iDestruct "Hpaths" as "[Hfail _]".
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_saved_array _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
      iApply (wps_if_ptr with "[]"); [exact Hv|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H.
      by iApply ("Hfail" with "[] Ha Hb Hc Herr").
    - destruct Hp as [-> Hp]. iDestruct "Hpaths" as "[_ Hsuccess]".
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wps_if_ptr with "Htest"); first apply val_to_of_loc.
      rewrite bool_decide_true; last done. by iApply ("Hsuccess" with "[] Ha Hb Hc Hok").
  Qed.
End Creation.
