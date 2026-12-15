From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields BufferMethods GCLinkFields ReserveCells ListFreelist
  ListNewCode ListNewFrame ListNewStart ListNewPop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Definition list_allocation R K v :=
    (∃ p, ⌜v = val_of_loc p⌝ ∗ wp_if_precond p ∗
      if decide (p = NULL_loc) then R else K p)%I.

  Lemma wps_list_fresh e f iv n K (Φ : val -> iProp Σ) :
    has_layout_loc (ln_size f) (it_layout i64) -> val_to_Z iv i64 = Some n ->
    ln_size f ↦ iv -∗ ln_op f ↦|void*| -∗ ln_free f ↦|void*| -∗
    WP call_ptr (ln_gc_new e) (ln_type e) {{ list_allocation (Φ (val_of_loc NULL_loc)) K }} -∗
    (∀ p, ⌜has_layout_loc (ln_op f) void*⌝ -∗
      ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗ K p -∗
      WPs Goto "#2" {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WPs Goto "#9" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hb Hc Hcall Hnext". list_new_jump. wps_bind. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl. rewrite /AddrOf. iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hresult".
    iDestruct "Hresult" as (p ->) "[Htest Hresult]".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_pointer_null with "Htest"). destruct (decide (p = NULL_loc)) as [->|Hne].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      list_new_jump. iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      by iApply (wps_list_new_return _ _ _ _ _ _ Ha Hv with "Ha Hb Hc Hresult").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      list_new_jump. by iApply ("Hnext" with "[] Ha Hb Hc Hresult").
  Qed.

  (* The positive branch lends the last cached pointer. The count and
     slot are returned before calling _Py_NewReference. An empty or
     disabled pool instead allocates through _PyObject_GC_New. *)
  Definition list_source e R K : iProp Σ :=
    (∃ t interp k, ⌜k ≤ 80⌝ ∗ freelist_context (ln_tls e) t interp ∗
      signed_cell (list_free_count interp) k ∗
      (freelist_context (ln_tls e) t interp -∗
        if decide (0 < k) then
          ∃ p, pointer_word (list_free_slot interp (k - 1)) p ∗
            (signed_cell (list_free_count interp) (k - 1) -∗
              pointer_word (list_free_slot interp (k - 1)) p -∗
              WP call_ptr (ln_ref e) p {{ _, K p }})
        else signed_cell (list_free_count interp) k -∗
          WP call_ptr (ln_gc_new e) (ln_type e) {{ list_allocation R K }}))%I.

  Lemma wps_list_object e f iv n K (Φ : val -> iProp Σ) :
    has_layout_loc (ln_size f) (it_layout i64) -> val_to_Z iv i64 = Some n ->
    list_pool_entries e -∗ ln_size f ↦ iv -∗ ln_op f ↦|void*| -∗ ln_free f ↦|void*| -∗
    list_source e (Φ (val_of_loc NULL_loc)) K -∗
    (∀ p, ⌜has_layout_loc (ln_op f) void*⌝ -∗
      ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗ K p -∗
      WPs Goto "#2" {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WPs Goto "#1" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hv) "Hpool Ha Hb Hc Hsource Hnext".
    iDestruct "Hsource" as (t interp k Hmax) "(Hctx & Hk & Hpick)".
    iAssert (loc_in_bounds (list_freelist interp) (ly_size struct__Py_list_freelist)) as "#Hbounds".
    { iDestruct "Hctx" as "[Hinterp _]". by iDestruct (freelist_bounds with "Hinterp") as "(_ & _ & $)". }
    iApply (wps_list_new_select with "Hpool Hctx Hk Hc").
    iIntros (Hc) "Hc Hctx Hk". iDestruct ("Hpick" with "Hctx") as "Hpick".
    destruct (decide (0 < k)) as [Hpos|Hempty].
    - iDestruct "Hpick" as (p) "[Hitem Href]".
      iApply (wps_list_reuse _ _ _ k p (K p) _ Hc ltac:(lia)
        with "Hbounds Hc Hb Hk Hitem Href").
      iIntros (Hb) "Hb Hc HK". by iApply ("Hnext" with "[] Ha Hb Hc HK").
    - iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      by iApply (wps_list_fresh _ _ _ _ _ _ Ha Hv with "Ha Hb Hc (Hpick Hk) Hnext").
  Qed.
End Allocate.
