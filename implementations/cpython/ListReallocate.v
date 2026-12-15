From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCAlloc ListAppendCode ListCells
  ListTake ListGrowth ListGrowthChecks ListResizeFrame ListResizeFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Reallocate.
  Context `{!refinedcG Σ}.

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
  Proof.
    iIntros (Ha Hb Hc Hv Hu Hx) "#Hset Ha Hb Hz Hm Hi Hc Hheader Hrequest".
    rewrite /resize_request. destruct (decide (fits_slots (grown_slots (n+1)))) as [Hfit|Hbig].
    - destruct (growth_fits _ Hx Hfit) as (Hslots & _ & Hbytes).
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
        by iApply (wps_resize_failure _ _ _ _ _ _ _ _ _ _ Hi Hr
          with "Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Heffect").
      + have -> := malloc_live_result _ _ Hr Hne. iDestruct "Heffect" as "[#Hfresh HK]".
        by iApply (wps_resize_success _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hi Hc Hv Hu Hslots
          with "Hset Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Hfresh HK").
    - resize_jump. iApply (wps_store _ _ _ PtrOp with "Hi"); first apply val_of_loc_n_length.
      iIntros (Hi) "Hi". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hc Hu with "Hc") as "Hc".
      by iApply (wps_resize_failure _ _ _ _ _ _ _ _ _ _ Hi (val_to_of_loc NULL_loc)
        with "Ha Hb Hz Hm Hi Hc Hheader Hrequest").
  Qed.
End Reallocate.
