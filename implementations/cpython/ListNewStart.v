From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCMalloc GCLinkFields ReserveCells IndexBounds
  ListFreelist ListNewCode ListNewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition new_bad_size e :=
  (Call (Val (ln_bad e)) [@{expr} &(Val (ln_file e)); i2v 265 i32])%E.

Definition list_free_count interp :=
  (list_freelist interp) at{struct__Py_list_freelist}ₗ "numfree".

Section Selection.
  Context `{!refinedcG Σ}.

  Definition list_pool_entries e : iProp Σ :=
    (fntbl_entry (ln_pool e) (impl_get_list_freelist (ln_lists e)) ∗
      fntbl_entry (ln_lists e) (impl__Py_object_freelists_GET (ln_thread e)) ∗
      fntbl_entry (ln_thread e) (impl__PyThreadState_GET (ln_tls e)))%I.

  Lemma wp_list_new_start e api iv n (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (list_new_body e) -∗
    (if decide (n < 0) then WP new_bad_size e {{ _, Φ (val_of_loc NULL_loc) }}
     else ∀ f, ⌜has_layout_loc (ln_size f) (it_layout i64)⌝ -∗
       ln_size f ↦ iv -∗ ln_op f ↦|void*| -∗ ln_free f ↦|void*| -∗
       WPs Goto "#1" {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hnext".
    iApply (wp_list_new_frame _ _ _ _ _ Hv with "Hfn").
    iIntros (f Ha) "Ha Hb Hc". list_new_jump. wps_bind.
    iPoseProof (read_negative_index _ _ _ Ha Hv) as "#Htest".
    iApply ("Htest" with "Ha"). iIntros (v Hneg) "Ha".
    destruct (decide (n < 0)) as [Hneg'|Hnonneg].
    - rewrite bool_decide_true in Hneg; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. list_new_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (ignored) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_list_new_return _ _ _ _ _ _ Ha Hv with "Ha Hb Hc HΦ").
    - rewrite bool_decide_false in Hneg; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. list_new_jump.
      by iApply ("Hnext" with "[] Ha Hb Hc").
  Qed.

  Lemma wp_list_pool_test P e p k (Φ : val -> iProp Σ) :
    reads_ptr P e p -∗ P -∗ signed_cell p k -∗
    (P -∗ signed_cell p k -∗ Φ (i2v (bool_to_Z (bool_decide (k > 0))) i32)) -∗
    WP ((i2v 80 i32) &&{IntOp i32, IntOp i32, i32}
      ((use{IntOp i32} e) >{IntOp i32, IntOp i32, i32} (i2v 0 i32)))%E {{ Φ }}.
  Proof.
    iIntros "#Hread HP Hk Hnext". rewrite /LogicalAnd.
    iApply (wp_if_int _ _ _ _ _ 80); first done.
    set rhs := ((use{IntOp i32} e) >{IntOp i32, IntOp i32, i32} (i2v 0 i32))%E.
    wp_bind. subst rhs. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread HP Hk"). iIntros (v Hv) "HP Hk".
    iApply (wp_int_gt _ _ _ k 0); [done|done|]. iNext.
    destruct (bool_decide (k > 0)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      by iApply ("Hnext" with "HP Hk").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      by iApply ("Hnext" with "HP Hk").
  Qed.

  Lemma wps_list_new_select e f t interp k Φ :
    list_pool_entries e -∗ freelist_context (ln_tls e) t interp -∗
    signed_cell (list_free_count interp) k -∗ ln_free f ↦|void*| -∗
    (⌜has_layout_loc (ln_free f) void*⌝ -∗ ln_free f ↦ val_of_loc (list_freelist interp) -∗
      freelist_context (ln_tls e) t interp -∗ signed_cell (list_free_count interp) k -∗
      WPs Goto (if decide (0 < k) then "#8" else "#9")
        {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WPs Goto "#1" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros "(Hpool & Hlists & Hget) Hctx Hk Hc Hnext".
    iAssert (loc_in_bounds (list_freelist interp) (ly_size struct__Py_list_freelist)) as "#Hb".
    { iDestruct "Hctx" as "[Hinterp _]". by iDestruct (freelist_bounds with "Hinterp") as "(_ & _ & $)". }
    list_new_jump. wps_bind.
    iPoseProof (wp_get_list_freelist with "Hpool Hlists Hget Hctx") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hctx]".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". wps_bind.
    iPoseProof (read_local_member _ _ struct__Py_list_freelist "numfree"
      Hc ltac:(by eexists) with "Hb") as "#Hread".
    iApply (wp_list_pool_test with "Hread Hc Hk"). iIntros "Hc Hk".
    destruct (decide (0 < k)).
    - rewrite bool_decide_true; last lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "[] Hc Hctx Hk").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "[] Hc Hctx Hk").
  Qed.
End Selection.
