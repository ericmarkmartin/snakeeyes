From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields ListWrite ListResizeCheck
  ListAppendCode ListTake ListCells ListGrowth ListGrowthChecks
  ListResizeFrame ListResizeTarget ListGrowthRound ListReallocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Resize.
  Context `{!refinedcG Σ}.


  Definition resize_step_request e base n cap R (K : loc -> iProp Σ) :=
    if keeps_storage cap (n+1) then K base else resize_request e base (grown_slots (n+1)) R K.

  Local Lemma wps_resize_selected env e f p base n target cap slots R K v u :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some target -> val_to_Z u u64 = Some slots ->
    0 < target -> 0 < slots ->
    fntbl_entry (resize_check_shared e) impl_ensure_shared_on_resize -∗
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦|void*| -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ resize_request e base slots R K -∗
    WPs Goto "#2" {{ resize_blocks env e f,
      resize_post f (resize_adjustment p base n target cap slots R K) }}.
  Proof.
    iIntros (Ha Hb Hc Hv Hu Hx Hslots) "#Hshared #Hset Ha Hb Hz Hm Hi Hc Hheader Hrequest".
    resize_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ target 0); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. resize_jump. resize_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "[]"); first by iApply (wp_ensure_shared_on_resize with "Hshared").
    iIntros (ignored) "_". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_growth_limit _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iPoseProof (wps_list_reallocate_at _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hv Hu Hslots
      with "Hset Ha Hb Hz Hm Hi Hc Hheader Hrequest") as "Hbranch".
    destruct (decide (fits_slots slots)) as [Hfit|Hbig].
    - rewrite bool_decide_true; last done. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last done. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  (* An arbitrary positive target may reuse the block, overallocate
     for a small change, or round a large increase to a multiple of four. *)
  Theorem wp_list_resize_positive env e p base n target cap v R K :
    val_to_Z v i64 = Some target -> 0 < target ≤ max_int i64 ->
    0 ≤ n -> 0 ≤ cap ->
    resize_entries env e -∗ list_header p base n cap -∗
    resize_target_request e base n target cap R K -∗
    WP call_index (resize_api e) p v
      {{ resize_adjustment p base n target cap (resize_capacity n target cap) R K }}.
  Proof.
    iIntros (Hv Hx Hn Hcap) "(#Hfn & #Hshared & #Hget & #Hset) (Hn & Hcap & Hitems) Hrequest".
    iApply (wp_resize_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f Ha Hb) "Ha Hb Hz Hm Hi Hc".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_number _ _ _ struct_listobject "allocated" cap
      ltac:(by eexists) with "Hself") as "#Halloc".
    resize_jump. wps_bind. iApply ("Halloc" with "[$Ha $Hcap]"). iIntros (cv Hcv) "[Ha Hcap]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hm"); first exact (val_to_Z_length _ _ _ Hcv).
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_keep_check _ _ _ _ _ _ _ Hm Hb Hcv Hv Hcap with "Hm Hb").
    iIntros "Hm Hb". iPoseProof (forget_int _ _ _ _ Hm Hcv with "Hm") as "Hm".
    rewrite /resize_target_request /resize_capacity.
    destruct (keeps_storage cap target) eqn:Hkeep.
    { iApply (wps_if _ _ _ _ _ _ _ 1); first done. resize_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_cast with "Hself") as "#Harg". iApply ("Harg" with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_wand with "[Hn]").
      { by iApply (wp_Py_SET_SIZE _ _ _ _ _ Hv with "Hset Hn"). }
      iIntros (ignored) "Hn". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      rewrite /resize_post. iFrame "Ha Hb Hz Hm Hi Hc". iRight. iSplit; first done.
      iExists base. by iFrame. }
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    resize_jump. resize_jump. wps_bind.
    iApply (wp_growth_expr _ _ _ _ Hb Hv Hx with "Hb"). iIntros (u Hu) "Hb".
    iApply (wps_store _ _ _ (IntOp u64) with "Hc"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hc) "Hc". wps_bind.
    iApply (wp_check_growth _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hv Hu Hx Hn
      with "Hget Ha Hb Hc Hn").
    iIntros "Ha Hb Hc Hn".
    have Hroom := chosen_slots_room n _ Hx.
    rewrite /chosen_slots in Hroom |- *.
    destruct (decide (target - n > grown_slots target - target)) as [Hbig|Hsmall].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      resize_jump. wps_bind. iApply (wp_rounded_expr _ _ _ _ Hb Hv Hx with "Hb").
      iIntros (rounded Hr) "Hb". iPoseProof (forget_int _ _ _ _ Hc Hu with "Hc") as "Hc".
      iApply (wps_store _ _ _ (IntOp u64) with "Hc"); first exact (val_to_Z_length _ _ _ Hr).
      iIntros (Hc') "Hc".
      by iApply (wps_resize_selected _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc' Hv Hr
        ltac:(lia) ltac:(lia) with "Hshared Hset Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Hrequest").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      resize_jump.
      by iApply (wps_resize_selected _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hv Hu
        ltac:(lia) ltac:(lia) with "Hshared Hset Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Hrequest").
  Qed.

  (* Resize to any smaller positive length or grow by one. A
     successful resize may still reuse the original backing array. *)
  Theorem wp_list_resize_to env e p base n target cap v R K :
    val_to_Z v i64 = Some target -> 0 < target ≤ max_int i64 ->
    0 ≤ n -> target - n ≤ 1 -> 0 ≤ cap ->
    resize_entries env e -∗ list_header p base n cap -∗
    target_request e base target cap R K -∗
    WP call_index (resize_api e) p v
      {{ resize_adjustment p base n target cap (adjusted_capacity target cap) R K }}.
  Proof.
    intros Hv Hx Hn Hchange Hcap.
    have Hresize := wp_list_resize_positive env e p base n target cap v R K Hv Hx Hn Hcap.
    rewrite /resize_target_request /resize_capacity (chosen_slots_small _ _ Hx Hchange) in Hresize.
    exact Hresize.
  Qed.

  (* Resize for one more item, at arbitrary valid capacity. A sparse
     backing array can trigger reallocation even with spare slots. *)
  Theorem wp_list_resize_step env e p base n cap v R K :
    val_to_Z v i64 = Some (n+1) -> 0 < n+1 ≤ max_int i64 -> 0 ≤ cap ->
    resize_entries env e -∗ list_header p base n cap -∗
    resize_step_request e base n cap R K -∗
    WP call_index (resize_api e) p v
      {{ resize_change p base n cap (inserted_capacity n cap) R K }}.
  Proof.
    intros Hv Hx Hcap. exact (wp_list_resize_to env e p base n (n+1) cap v R K
      Hv Hx ltac:(lia) ltac:(lia) Hcap).
  Qed.

  (* Specialization of list_resize to one-element growth of a full list.
     No reallocation takes place on oversized requests. In either failure
     case all three list fields still have their original values. *)
  Theorem wp_list_resize_append env e p base n v R K :
    val_to_Z v i64 = Some (n+1) -> 0 < n+1 ≤ max_int i64 ->
    resize_entries env e -∗ list_header p base n n -∗
    resize_request e base (grown_slots (n+1)) R K -∗
    WP call_index (resize_api e) p v {{ list_resize_result p base n R K }}.
  Proof.
    iIntros (Hv Hx) "#Hentries Hheader Hrequest".
    iPoseProof (wp_list_resize_step env e p base n n v R K Hv Hx ltac:(lia)
      with "Hentries Hheader [Hrequest]") as "Hcall".
    { by rewrite /resize_step_request full_reallocates. }
    by iEval (rewrite /inserted_capacity full_reallocates) in "Hcall".
  Qed.
End Resize.
