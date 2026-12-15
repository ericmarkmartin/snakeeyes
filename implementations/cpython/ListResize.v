From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields IndexBounds GCLinkControls
  ListAppendCode ListTake ListCells ListGrowth ListGrowthChecks
  ListResizeFrame ListReallocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Resize.
  Context `{!refinedcG Σ}.

  (* Specialization of list_resize to one-element growth of a full list.
     No reallocation takes place on oversized requests. In either failure
     case all three list fields still have their original values. *)
  Theorem wp_list_resize_append env e p base n v R K :
    val_to_Z v i64 = Some (n+1) -> 0 < n+1 ≤ max_int i64 ->
    resize_entries env e -∗ list_header p base n n -∗
    resize_request e base (grown_slots (n+1)) R K -∗
    WP call_index (resize_api e) p v {{ list_resize_result p base n R K }}.
  Proof.
    iIntros (Hv Hx) "(#Hfn & #Hshared & #Hget & #Hset) (Hn & Hcap & Hitems) Hrequest".
    iApply (wp_resize_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f Ha Hb) "Ha Hb Hz Hm Hi Hc".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_number _ _ _ struct_listobject "allocated" n
      ltac:(by eexists) with "Hself") as "#Halloc".
    resize_jump. wps_bind. iApply ("Halloc" with "[$Ha $Hcap]"). iIntros (cv Hcv) "[Ha Hcap]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hm"); first exact (val_to_Z_length _ _ _ Hcv).
    iIntros (Hm) "Hm". wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hcv with "Hm"). iIntros "Hm".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_int_ge _ _ _ _ _ _ Hcv Hv). iNext. rewrite bool_decide_false; last lia.
    rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iPoseProof (forget_int _ _ _ _ Hm Hcv with "Hm") as "Hm".
    resize_jump. resize_jump. wps_bind.
    iApply (wp_growth_expr _ _ _ _ Hb Hv Hx with "Hb"). iIntros (u Hu) "Hb".
    iApply (wps_store _ _ _ (IntOp u64) with "Hc"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hc) "Hc". wps_bind.
    iApply (wp_skip_growth _ _ _ _ _ _ _ _ _ Ha Hb Hc Hv Hu Hx with "Hget Ha Hb Hc Hn").
    iIntros "Ha Hb Hc Hn". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    resize_jump. resize_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ (n+1) 0); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. resize_jump. resize_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "[]"); first by iApply (wp_ensure_shared_on_resize with "Hshared").
    iIntros (ignored) "_". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_growth_limit _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iPoseProof (wps_list_reallocate _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hv Hu Hx
      with "Hset Ha Hb Hz Hm Hi Hc [$Hn $Hcap $Hitems] Hrequest") as "Hbranch".
    destruct (decide (fits_slots (grown_slots (n+1)))) as [Hfit|Hbig].
    - rewrite bool_decide_true; last done. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last done. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.
End Resize.
