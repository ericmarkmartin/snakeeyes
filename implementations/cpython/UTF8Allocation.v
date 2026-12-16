From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack CString Branch.
From SnakeEyes.CPython Require Import BufferAddress BufferMethods Thread ReferenceWrappers
  UTF8Frame UTF8Start UTF8Single UnicodeDecode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition new_ascii e (iv : val) :=
  Call (Val (uw_new e)) [Val iv; Val (i2v 127 u32)].

Section Allocation.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  Lemma buffer_cursor p data k :
    0 ≤ k ≤ character_count data ->
    byte_buffer p data -∗ loc_in_bounds (p +ₗ k) 0.
  Proof.
    iIntros (Hk) "(%bytes & %Hdata & Hp)". destruct Hdata as [_ <-].
    iDestruct (heap_mapsto_loc_in_bounds with "Hp") as "#Hb".
    rewrite /character_count length_fmap in Hk.
    iApply (loc_in_bounds_offset with "Hb"); first done.
    - simpl. unfold addr. lia.
    - rewrite length_fmap /=. unfold addr. lia.
  Qed.

  Lemma buffer_limit p data :
    byte_buffer p data -∗ loc_in_bounds (p +ₗ character_count data) 0.
  Proof. apply buffer_cursor. rewrite /character_count. lia. Qed.

  Definition ascii_space (R : iProp Σ) K v :=
    (⌜val_to_loc v = Some NULL_loc⌝ ∗ R ∨
      ∃ u, ⌜v = val_of_loc u ∧ u ≠ NULL_loc⌝ ∗ wp_if_precond u ∗ K u)%I.

  Definition uf_storage f p n u :=
    (⌜has_layout_loc (uf_starts f) void* ∧ has_layout_loc (uf_end f) void* ∧
      has_layout_loc (uf_u f) void*⌝ ∗ uf_starts f ↦ val_of_loc p ∗
      uf_end f ↦ val_of_loc (p +ₗ n) ∗ uf_u f ↦ val_of_loc u)%I.

  Lemma forget_storage f p n u :
    uf_storage f p n u -∗ uf_locals f.
  Proof.
    iIntros "(%Hl & Hbase & Hend & Hu)". destruct Hl as (Hbase & Hend & Hu).
    iPoseProof (forget_pointer _ _ Hbase with "Hbase") as "Hbase".
    iPoseProof (forget_pointer _ _ Hend with "Hend") as "Hend".
    iPoseProof (forget_pointer _ _ Hu with "Hu") as "Hu". by iFrame.
  Qed.

  (* The end address is one past the last input byte. On allocation
     failure neither the input contents nor the count slot is touched. *)
  Lemma wps_utf8_allocate e f p iv n out K Φ :
    uf_layout f -> val_to_Z iv i64 = Some n ->
    loc_in_bounds (p +ₗ n) 0 -∗ uf_inputs f p iv out -∗ uf_locals f -∗
    WP new_ascii e iv {{ ascii_space (Φ (val_of_loc NULL_loc)) K }} -∗
    (∀ u, ⌜u ≠ NULL_loc⌝ -∗ uf_inputs f p iv out -∗ uf_storage f p n u -∗ K u -∗
      WPs Goto "#3" {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WPs Goto "#2" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hi) "#Hb (Hs & Hn & Hout) (Hend & Hu & Hbase) Halloc Hnext".
    have [Hs [Hn Hout]] := Hl.
    utf8_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wps_store _ _ _ PtrOp with "Hbase"); first apply val_of_loc_n_length.
    iIntros (Hbase) "Hbase". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hi with "Hn"). iIntros "Hn". iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_add_bytes _ _ _ _ Hi with "Hb").
    iApply (wps_store _ _ _ PtrOp with "Hend"); first apply val_of_loc_n_length.
    iIntros (Hend) "Hend". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hn Hi with "Hn"). iIntros "Hn".
    iApply (wp_cast_int _ _ (i2v 127 u32) 127); [done|done|]. iNext.
    iApply (wp_wand with "Halloc"). iIntros (v) "Hspace".
    iDestruct "Hspace" as "[[%Hv Hfail]|Hok]".
    - iApply (wps_store _ _ _ PtrOp with "Hu"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hu) "Hu". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hu Hv with "Hu"). iIntros "Hu".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      utf8_jump. iApply wps_return.
      iPoseProof (forget_reference _ _ _ Hu Hv with "Hu") as "Hu".
      iPoseProof (forget_pointer _ _ Hbase with "Hbase") as "Hbase".
      iPoseProof (forget_pointer _ _ Hend with "Hend") as "Hend".
      by iApply (uf_close _ _ _ _ _ _ _ Hl Hi with "[$Hs $Hn $Hout] [$Hu $Hbase $Hend] Hfail").
    - iDestruct "Hok" as (u [-> Hnz]) "[Htest Hsuccess]".
      iApply (wps_store _ _ _ PtrOp with "Hu"); first apply val_of_loc_n_length.
      iIntros (Hu) "Hu". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hu with "Hu"). iIntros "Hu".
      iApply (wp_pointer_null with "Htest"). rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. utf8_jump.
      by iApply ("Hnext" $! u with "[] [$Hs $Hn $Hout] [$Hbase $Hend $Hu] Hsuccess").
  Qed.
End Allocation.
