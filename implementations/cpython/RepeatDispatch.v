From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame ListRepeatCode RepeatProbe.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Local Ltac repeat_load a p t table Ha :=
    iPoseProof (field_bounds with "Htype") as "#B";
    indexed_jump; wps_bind; iApply wp_left_operand;
    iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha";
    iApply (wp_test_nonnull with "B");
    iApply (wps_if _ _ _ _ _ _ _ 0); [done|];
    indexed_jump; indexed_jump;
    iPoseProof (read_table SeqMethods _ a p t table Ha with "Hget") as "#Hread";
    wps_bind; iApply ("Hread" with "[$Ha $Htype $Htable]");
    iIntros "((Ha & Htype) & Htable)";
    iApply (wps_store _ _ _ PtrOp with "Hm"); [apply val_of_loc_n_length|];
    iIntros (Hm) "Hm".

  Theorem wp_PySequence_Repeat e api p iv n t table fn Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    object_type p t -∗ methods SeqMethods t table -∗ repeat_method false table (Some fn) -∗
    (object_type p t -∗ methods SeqMethods t table -∗ repeat_method false table (Some fn) -∗
      WP call_index (fn_loc fn) p iv {{ repeat_result Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hapi Hget Htype Htable Hmethod Hnext".
    iApply (wp_indexed_frame (repeat_body e) "o" "count" _ _ _ _ _ eq_refl eq_refl Hi
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|res [|m [|num [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hout & Hres & Hm & Hnum & _)".
    repeat_load a p t table Ha.
    iApply (wps_repeat_test m table false _ _ _ _ _ _ Hm with "Hm Hmethod").
    iIntros "Hm Hmethod". indexed_jump.
    iApply (wps_repeat_invoke _ _ _ _ _ _ _ _ false _ _ _ Φ Ha Hb Hm Hi
      with "Ha Hb Hm Hres Hmethod (Hnext Htype Htable)").
    iIntros (v) "Ha Hb Hm Hres HΦ". rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.

  Definition repeat_choice (inplace : bool) table fn :=
    if inplace then repeat_method true table (Some fn)
    else (repeat_method true table None ∗ repeat_method false table (Some fn))%I.

  (* A present in-place slot wins regardless of the ordinary slot.
     If only the ordinary slot is present CPython takes it directly. *)
  Theorem wp_PySequence_InPlaceRepeat e api p iv n t table inplace fn Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    object_type p t -∗ methods SeqMethods t table -∗ repeat_choice inplace table fn -∗
    (object_type p t -∗ methods SeqMethods t table -∗ repeat_choice inplace table fn -∗
      WP call_index (fn_loc fn) p iv {{ repeat_result Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hapi Hget Htype Htable Hmethod Hnext".
    iApply (wp_indexed_frame (inplace_repeat_body e) "o" "count" _ _ _ _ _ eq_refl eq_refl Hi
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|res [|inres [|m [|num [|? ?]]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hout & Hres & Hinres & Hm & Hnum & _)".
    repeat_load a p t table Ha.
    destruct inplace.
    - iApply (wps_repeat_test m table true (Some fn) _ _ _ _ _ Hm with "Hm Hmethod").
      iIntros "Hm Hmethod". indexed_jump.
      iApply (wps_repeat_invoke _ _ _ _ _ _ _ _ true _ _ _ Φ Ha Hb Hm Hi
        with "Ha Hb Hm Hinres Hmethod (Hnext Htype Htable)").
      iIntros (v) "Ha Hb Hm Hinres HΦ". rewrite /indexed_post /indexed_locals /=. by iFrame.
    - iDestruct "Hmethod" as "[Hmissing Hmethod]".
      iApply (wps_repeat_test m table true None _ _ _ _ _ Hm with "Hm Hmissing").
      iIntros "Hm Hmissing". indexed_jump. indexed_jump.
      iApply (wps_repeat_test m table false (Some fn) _ _ _ _ _ Hm with "Hm Hmethod").
      iIntros "Hm Hmethod". indexed_jump.
      iApply (wps_repeat_invoke _ _ _ _ _ _ _ _ false _ _ _ Φ Ha Hb Hm Hi
        with "Ha Hb Hm Hres Hmethod [Htype Htable Hmissing Hnext]").
      { iIntros "Hmethod". by iApply ("Hnext" with "Htype Htable [$Hmissing $Hmethod]"). }
      iIntros (v) "Ha Hb Hm Hres HΦ". rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.
End Dispatch.
