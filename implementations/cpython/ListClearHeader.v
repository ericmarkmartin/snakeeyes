From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode ListClearFrame ListShiftOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Header.
  Context `{!refinedcG Σ}.

  Lemma wps_clear_enter e f p base Φ :
    has_layout_loc (cl_self f) void* -> cl_self f ↦ val_of_loc p -∗
    list_items p base -∗ cl_items f ↦|void*| -∗
    (cl_self f ↦ val_of_loc p -∗ list_items p base -∗ pointer_word (cl_items f) base -∗
      WP BinOp (EqOp i32) PtrOp PtrOp (Val base) (Val NULL_loc)
        {{ v, WPs (if{IntOp i32, Some "#1"}: Val v then Goto "#5" else Goto "#6")
          {{ clear_blocks e f, Φ }} }}) -∗
    WPs Goto "#0" {{ clear_blocks e f, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hitems Hit Hnext".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Hread".
    clear_jump. wps_bind. iApply ("Hread" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wps_store _ _ _ PtrOp with "Hit"); first apply val_of_loc_n_length.
    iIntros (Hit) "Hit". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hit with "Hit"). iIntros "Hit".
    by iApply ("Hnext" with "Ha Hitems [$Hit]").
  Qed.

  (* Empty the public header before running even the first release.
     A later callback may fill it again, so the loop keeps only the
     detached array and its private index. *)
  Lemma wps_clear_header e f p base n cap Φ :
    has_layout_loc (cl_self f) void* -> 0 ≤ n ->
    fntbl_entry (cl_size e) impl_Py_SIZE -∗ fntbl_entry (cl_set_size e) impl_Py_SET_SIZE -∗
    cl_self f ↦ val_of_loc p -∗ list_header p base n cap -∗ cl_i f ↦|it_layout i64| -∗
    (cl_self f ↦|void*| -∗ list_header p NULL_loc 0 0 -∗ number (cl_i f) (n-1) -∗
      WPs Goto "#2" {{ clear_blocks e f, Φ }}) -∗
    WPs Goto "#1" {{ clear_blocks e f, Φ }}.
  Proof.
    iIntros (Ha Hpos) "#Hsize #Hset Ha (Hn & Hcap & Hitems) Hi Hnext".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hlength".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlength") as "#Hread".
    clear_jump. wps_bind. iApply ("Hread" with "[$Ha $Hn]"). iIntros (v Hv) "[Ha Hn]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hi) "Hi". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hself") as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    have Hz : val_to_Z (i2v 0 i64) i64 = Some 0 by done.
    iPoseProof (wp_Py_SET_SIZE _ _ _ _ _ Hz with "Hset Hn") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (ret) "Hn".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_list_items _ _ _ _ NULL_loc with "Hself Ha Hitems"). iIntros "Ha Hitems".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_list_number _ _ _ struct_listobject "allocated" cap _ 0
      with "Hself Ha Hcap"); [by eexists|done|]. iIntros "Ha Hcap".
    wps_bind. iApply (wp_previous_index _ n _ Hpos with "[Hi]"); first by iExists v; iFrame.
    iIntros (u Hu) "Hi". iPoseProof (number_layout with "Hi") as "Hi".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hi') "Hi". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply ("Hnext" with "Ha [$Hn $Hcap $Hitems] [Hi]"). iExists u. by iFrame.
  Qed.
End Header.
