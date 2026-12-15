From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReservePop ListCells ListResizeFrame
  ListNewCode ListNewFrame ListNewSpace.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  Definition list_commit e p base n (Φ : val -> iProp Σ) :=
    (list_header p base n n -∗ WP call_ptr (ln_track e) p {{ _, Φ (val_of_loc p) }})%I.

  (* The item array is installed before the length and capacity.
     The collector receives the fully initialized header. *)
  Lemma wps_list_new_finish e f iv n p base Φ :
    has_layout_loc (ln_size f) (it_layout i64) -> has_layout_loc (ln_op f) void* ->
    val_to_Z iv i64 = Some n ->
    fntbl_entry (ln_set_size e) impl_Py_SET_SIZE -∗
    ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗
    blank_size p -∗ blank_capacity p -∗ list_items p base -∗ list_commit e p base n Φ -∗
    WPs Goto "#3" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hv) "Hset Ha Hb Hc Hn Hcap Hitems Hcommit".
    iPoseProof (read_local _ p Hb) as "#Hself".
    iPoseProof (read_cast with "Hself") as "#Harg".
    list_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "Hb"). iIntros "Hb".
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "[Hset Hn]").
    { by iApply (wp_init_list_size _ _ _ _ Hv with "Hset Hn"). }
    iIntros (ignored) "Hn". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wps_init_number _ _ _ struct_listobject "allocated" iv n with "Hself Hb Hcap");
      [by eexists|done|].
    iIntros "Hb Hcap".
    iPoseProof ("Hcommit" with "[$Hn $Hcap $Hitems]") as "Htrack".
    iApply (wps_reserve_callback _ _ _ _ _ _ _ Hb with "Hb Htrack"). iIntros "Hb HΦ".
    wps_bind. iApply ("Harg" with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    by iApply (wps_list_new_return _ _ _ _ _ _ Ha Hv with "Ha Hb Hc HΦ").
  Qed.
End Finish.
