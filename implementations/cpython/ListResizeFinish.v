From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread TruthOps
  ListCells ListWrite ListAppendCode ListTake ListGrowth ListResizeFrame ListResizeTarget.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  (* NULL from the allocator and the synthetic NULL on an oversized
     request use the same error block. No field has been changed. *)
  Lemma wps_resize_failure_at env e f p base n target cap slots R K v :
    has_layout_loc (rf_items f) void* -> val_to_loc v = Some NULL_loc ->
    rf_self f ↦|void*| -∗ rf_new f ↦|it_layout i64| -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ v -∗ rf_growth f ↦|it_layout u64| -∗
    list_header p base n cap -∗ resize_report e R -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap slots R K) }}.
  Proof.
    iIntros (Hi Hv) "Ha Hb Hz Hm Hi Hc Hheader Hreport".
    resize_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    resize_jump. wps_bind. iApply (wp_wand with "Hreport"). iIntros (ignored) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
    iPoseProof (forget_reference _ _ _ Hi Hv with "Hi") as "Hi".
    rewrite /resize_post. iFrame "Ha Hb Hz Hm Hi Hc". iLeft. by iFrame.
  Qed.

  Lemma wps_resize_failure_to env e f p base n target cap R K v :
    has_layout_loc (rf_items f) void* -> val_to_loc v = Some NULL_loc ->
    rf_self f ↦|void*| -∗ rf_new f ↦|it_layout i64| -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ v -∗ rf_growth f ↦|it_layout u64| -∗
    list_header p base n cap -∗ resize_report e R -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap (grown_slots target) R K) }}.
  Proof. exact (wps_resize_failure_at env e f p base n target cap (grown_slots target)
    R K v). Qed.

  Lemma wps_resize_failure env e f p base n cap R K v :
    has_layout_loc (rf_items f) void* -> val_to_loc v = Some NULL_loc ->
    rf_self f ↦|void*| -∗ rf_new f ↦|it_layout i64| -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ v -∗ rf_growth f ↦|it_layout u64| -∗
    list_header p base n cap -∗ resize_report e R -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_change p base n cap (grown_slots (n+1)) R K) }}.
  Proof. exact (wps_resize_failure_to env e f p base n (n+1) cap R K v). Qed.

  Lemma wps_resize_success_at env e f p base n target cap slots R K v u fresh :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_items f) void* -> has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some target -> val_to_Z u u64 = Some slots ->
    slots ∈ i64 ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ val_of_loc fresh -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ loc_in_bounds fresh 0 -∗ K fresh -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap slots R K) }}.
  Proof.
    iIntros (Ha Hb Hi Hc Hv Hu Hfit) "#Hset Ha Hb Hz Hm Hi Hc (Hn & Hcap & Hitems) #Hfresh HK".
    iPoseProof (read_local _ _ Ha) as "#Hself".
    resize_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hi with "Hi"). iIntros "Hi".
    iApply (wp_test_nonnull with "Hfresh"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    resize_jump. resize_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Hi with "Hi"). iIntros "Hi".
    iApply (wps_list_items with "Hself Ha Hitems"). iIntros "Ha Hitems".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hself") as "#Harg". iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_wand with "[Hn]").
    { by iApply (wp_Py_SET_SIZE _ _ _ _ _ Hv with "Hset Hn"). }
    iIntros (ignored) "Hn". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ _ _ _ Hu Hfit). iIntros (r Hr).
    iApply (wps_list_number _ _ _ struct_listobject "allocated" cap r slots
      with "Hself Ha Hcap"); [by eexists|done|].
    iIntros "Ha Hcap". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hi with "Hi") as "Hi".
    iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hu with "Hc") as "Hc".
    rewrite /resize_post. iFrame "Ha Hb Hz Hm Hi Hc". iRight. iSplit; first done.
    iExists fresh. by iFrame.
  Qed.

  Lemma wps_resize_success_to env e f p base n target cap R K v u fresh :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_items f) void* -> has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some target -> val_to_Z u u64 = Some (grown_slots target) ->
    grown_slots target ∈ i64 ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ val_of_loc fresh -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ loc_in_bounds fresh 0 -∗ K fresh -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_adjustment p base n target cap (grown_slots target) R K) }}.
  Proof. exact (wps_resize_success_at env e f p base n target cap (grown_slots target)
    R K v u fresh). Qed.

  Lemma wps_resize_success env e f p base n cap R K v u fresh :
    has_layout_loc (rf_self f) void* -> has_layout_loc (rf_new f) (it_layout i64) ->
    has_layout_loc (rf_items f) void* -> has_layout_loc (rf_growth f) (it_layout u64) ->
    val_to_Z v i64 = Some (n+1) -> val_to_Z u u64 = Some (grown_slots (n+1)) ->
    grown_slots (n+1) ∈ i64 ->
    fntbl_entry (append_set_size env) impl_Py_SET_SIZE -∗
    rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
    rf_cap f ↦|it_layout i64| -∗ rf_items f ↦ val_of_loc fresh -∗ rf_growth f ↦ u -∗
    list_header p base n cap -∗ loc_in_bounds fresh 0 -∗ K fresh -∗
    WPs Goto "#4" {{ resize_blocks env e f, resize_post f (resize_change p base n cap (grown_slots (n+1)) R K) }}.
  Proof. exact (wps_resize_success_to env e f p base n (n+1) cap R K v u fresh). Qed.
End Finish.
