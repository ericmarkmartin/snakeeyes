From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCAlloc ListAppendCode ListCells
  ListTake ListGrowth ListGrowthChecks ListResizeFrame ListResizeTarget ListResizeFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma positive_slots_fit m :
  0 < m -> fits_slots m -> m ∈ i64 ∧ 0 < m * 8 ≤ max_int i64 ∧ m * 8 ∈ u64.
Proof.
  intros Hm Hfit. change (m ≤ (2^63 - 1) / 8) in Hfit.
  change (-2^63 ≤ m ≤ 2^63 - 1 ∧ 0 < m * 8 ≤ 2^63 - 1 ∧ 0 ≤ m * 8 ≤ 2^64 - 1).
  lia.
Qed.

Section Reallocate.
  Context `{!refinedcG Σ}.

  Lemma wps_list_reallocate_at env e f p base n target cap slots R K v u :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some target -> val_to_Z u u64 = Some slots ->
    0 < slots ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦|void*| -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ resize_request e base slots R K -∗
    WPs Goto (if decide (fits_slots slots) then "#8" else "#9")
      {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap slots R K) }}.
  Proof.
    iIntros (Ha Hb Hc Hv Hu Hx) "#Hset Ha Hb Hz Hm Hi Hc Hheader Hrequest".
    rewrite /resize_request. destruct (decide (fits_slots slots)) as [Hfit|Hbig].
    - destruct (positive_slots_fit _ Hx Hfit) as (Hslots & _ & Hbytes).
      resize_jump. wps_bind.
      iApply (wp_growth_bytes _ _ _ _ Hc Hu Hbytes with "Hc"). iIntros (w Hw) "Hc".
      iApply (wps_store _ _ _ (IntOp u64) with "Hz"); first exact (val_to_Z_length _ _ _ Hw).
      iIntros (Hz) "Hz". wps_bind. iApply wp_operand.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iDestruct "Hheader" as "(Hn & Hcap & Hitems)".
      iPoseProof (read_local _ p Ha) as "#Hself".
      iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
      iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
      iApply (wp_int_local _ _ _ _ _ Hz Hw with "Hz"). iIntros "Hz".
      iPoseProof ("Hrequest" $! w with "[]") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (fresh Hr) "Heffect".
      iApply (wp_cast_loc _ _ fresh); first done. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hi"); first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
      iIntros (Hi) "Hi". iPoseProof (forget_int _ _ _ _ Hz Hw with "Hz") as "Hz".
      rewrite /resize_effect. destruct (decide (fresh = NULL_loc)) as [->|Hne].
      + iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
        iPoseProof (forget_int _ _ _ _ Hc Hu with "Hc") as "Hc".
        by iApply (wps_resize_failure_at _ _ _ _ _ _ _ _ _ _ _ _ Hi Hr
          with "Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Heffect").
      + have -> := malloc_live_result _ _ Hr Hne. iDestruct "Heffect" as "[#Hfresh HK]".
        by iApply (wps_resize_success_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hi Hc Hv Hu Hslots
          with "Hset Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Hfresh HK").
    - resize_jump. iApply (wps_store _ _ _ PtrOp with "Hi"); first apply val_of_loc_n_length.
      iIntros (Hi) "Hi". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hc Hu with "Hc") as "Hc".
      by iApply (wps_resize_failure_at _ _ _ _ _ _ _ _ _ _ _ _ Hi (val_to_of_loc NULL_loc)
        with "Ha Hb Hz Hm Hi Hc Hheader Hrequest").
  Qed.

  Lemma wps_list_reallocate_to env e f p base n target cap R K v u :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some target -> val_to_Z u u64 = Some (grown_slots target) ->
    0 < target ≤ max_int i64 ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦|void*| -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ resize_request e base (grown_slots target) R K -∗
    WPs Goto (if decide (fits_slots (grown_slots target)) then "#8" else "#9")
      {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap (grown_slots target) R K) }}.
  Proof.
    intros Ha Hb Hc Hv Hu Hx.
    destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & Hextra).
    exact (wps_list_reallocate_at env e f p base n target cap (grown_slots target)
      R K v u Ha Hb Hc Hv Hu ltac:(lia)).
  Qed.

  Lemma wps_list_reallocate env e f p base n cap R K v u :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some (n+1) -> val_to_Z u u64 = Some (grown_slots (n+1)) ->
    0 < n+1 ≤ max_int i64 ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦|void*| -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ resize_request e base (grown_slots (n+1)) R K -∗
    WPs Goto (if decide (fits_slots (grown_slots (n+1))) then "#8" else "#9")
      {{ resize_blocks env e f, resize_post f (resize_change p base n cap (grown_slots (n+1)) R K) }}.
  Proof. exact (wps_list_reallocate_to env e f p base n (n+1) cap R K v u). Qed.
End Reallocate.
