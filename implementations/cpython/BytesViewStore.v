From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Stack Branch Ssize StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen TruthOps
  UTF8FillBuffer BytesViewCode BytesViewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_length_branch (old : option val) := if available old then "#4" else "#5".

Section Store.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma bytes_pointer_out s old p :
    pointer_word s p -∗ pointer_out s (Some old) (Some (val_of_loc p)).
  Proof.
    iIntros "[%Hs Hs]". iFrame. iPureIntro. split; first done. apply val_of_loc_n_length.
  Qed.

  Lemma wp_bytes_length_present c len saved Φ :
    pointer_word c len -∗ size_out len saved None -∗
    (pointer_word c len -∗ size_out len saved None -∗
      Φ (i2v (bool_to_Z (available saved)) i32)) -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (use{PtrOp} (Val c))%E (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros "Hc Hout Hnext". iApply wp_left_operand.
    iApply (read_cursor with "Hc"). iIntros "Hc". destruct saved as [old|].
    - iAssert (loc_in_bounds len 0) as "#Hb".
      { iDestruct (output_layout with "Hout") as (v Hv Hlen) "Hv".
        by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
      iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
      iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
      rewrite bool_decide_true; last by intros ->. by iApply ("Hnext" with "Hc Hout").
    - iDestruct "Hout" as %[-> _]. iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_false; last by intros Hne; apply Hne.
      by iApply ("Hnext" with "Hc []").
  Qed.

  (* Write the data pointer before testing whether a length slot
     was supplied. Even the embedded-NUL failure observes this store. *)
  Lemma wps_bytes_store e a b c p s len old saved Φ :
    fntbl_entry (bv_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
    pointer_out s (Some old) None -∗ size_out len saved None -∗
    (pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
      pointer_word s (p +ₗ 32) -∗ size_out len saved None -∗
      WPs Goto (bytes_length_branch saved) {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}) -∗
    WPs Goto "#2" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}.
  Proof.
    iIntros "Hfn Hbound Ha Hb Hc [%Hlayout Hslot] Hsize Hnext".
    destruct Hlayout as [Hs Hold].
    bytes_view_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor a p) as "#Harg". iPoseProof (read_cast with "Harg") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyBytes_AS_STRING _ p with "Hfn Hbound") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v Hv). wps_bind. subst v.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wps_store _ _ _ PtrOp with "[Hslot]"); first apply val_of_loc_n_length.
    { iExists old. by iFrame. }
    iIntros (_) "Hslot". wps_bind.
    iApply (wp_bytes_length_present with "Hc Hsize"). iIntros "Hc Hsize".
    iApply wps_if; first apply i2v_bool_Some.
    destruct saved; by iApply ("Hnext" with "Ha Hb Hc [$Hslot] Hsize").
  Qed.
End Store.
