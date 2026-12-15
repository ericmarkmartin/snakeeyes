From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame Probe SequenceProbe ListConcatCode ConcatProbe.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition ptr_missing (a : loc) :=
    BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc).

  Lemma read_valid_local a p :
    has_layout_loc a void* -> loc_in_bounds p 0 -∗
    reads_flag (a ↦ val_of_loc p) (ptr_missing a) false.
  Proof.
    intros Ha. iIntros "#Hp !>" (Φ) "Ha Hnext". rewrite /ptr_missing.
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hp"). by iApply ("Hnext" with "[] Ha").
  Qed.

  Lemma read_valid_pair a b p q :
    has_layout_loc a void* -> has_layout_loc b void* ->
    loc_in_bounds p 0 -∗ loc_in_bounds q 0 -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ val_of_loc q)
      (LogicalOr (IntOp i32) (IntOp i32) i32 (ptr_missing a) (ptr_missing b)) false.
  Proof.
    iIntros (Ha Hb) "#Hp #Hq". iApply (flag_or _ _ _ false false).
    - iApply (flag_access _ (a ↦ val_of_loc p)%I with "[] []").
      + iIntros "!> [$ Hb] Ha". by iFrame.
      + by iApply (read_valid_local with "Hp").
    - iApply (flag_access _ (b ↦ val_of_loc q)%I with "[] []").
      + iIntros "!> [Ha $] Hb". by iFrame.
      + by iApply (read_valid_local with "Hq").
  Qed.

  Local Ltac concat_load a b p q t table Ha Hb :=
    iPoseProof (field_bounds with "Htype") as "#B";
    iPoseProof (read_valid_pair a b p q Ha Hb with "B Hq") as "#Hpair";
    indexed_jump; wps_bind; iApply ("Hpair" with "[$Ha $Hb]");
    iIntros (guard Hguard) "[Ha Hb]";
    iApply (wps_if _ _ _ _ _ _ _ 0); [done|];
    indexed_jump; indexed_jump;
    iPoseProof (read_table SeqMethods _ a p t table Ha with "Hget") as "#Hread";
    wps_bind; iApply ("Hread" with "[$Ha $Htype $Htable]");
    iIntros "((Ha & Htype) & Htable)";
    iApply (wps_store _ _ _ PtrOp with "Hm"); [apply val_of_loc_n_length|];
    iIntros (Hm) "Hm".

  Theorem wp_PySequence_Concat e api p q t table fn Φ :
    loc_in_bounds q 0 -∗
    fntbl_entry api (concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    object_type p t -∗ methods SeqMethods t table -∗ concat_method false table (Some fn) -∗
    (object_type p t -∗ methods SeqMethods t table -∗ concat_method false table (Some fn) -∗
      WP call_pair (fn_loc fn) p q {{ pointer_result Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "#Hq Hapi Hget Htype Htable Hmethod Hnext".
    iApply (wp_pair_frame (concat_body e) "s" "o" _ _ _ _ eq_refl eq_refl
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|res [|m [|? ?]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hout & Hres & Hm & _)".
    concat_load a b p q t table Ha Hb.
    iApply (wps_concat_test m table false _ _ _ _ _ _ Hm with "Hm Hmethod").
    iIntros "Hm Hmethod". indexed_jump.
    iApply (wps_concat_invoke _ _ _ _ _ _ _ false _ _ _ Φ Ha Hb Hm
      with "Ha Hb Hm Hres Hmethod (Hnext Htype Htable)").
    iIntros (v) "Ha Hb Hm Hres HΦ". rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.

  Definition concat_choice (inplace : bool) table fn :=
    if inplace then concat_method true table (Some fn)
    else (concat_method true table None ∗ concat_method false table (Some fn))%I.

  (* A present in-place slot wins regardless of the ordinary slot.
     If only the ordinary slot is present CPython takes it directly. *)
  Theorem wp_PySequence_InPlaceConcat e api p q t table inplace fn Φ :
    loc_in_bounds q 0 -∗
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    object_type p t -∗ methods SeqMethods t table -∗ concat_choice inplace table fn -∗
    (object_type p t -∗ methods SeqMethods t table -∗ concat_choice inplace table fn -∗
      WP call_pair (fn_loc fn) p q {{ pointer_result Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "#Hq Hapi Hget Htype Htable Hmethod Hnext".
    iApply (wp_pair_frame (inplace_concat_body e) "s" "o" _ _ _ _ eq_refl eq_refl
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|res [|inres [|m [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hout & Hres & Hinres & Hm & _)".
    concat_load a b p q t table Ha Hb.
    destruct inplace.
    - iApply (wps_concat_test m table true (Some fn) _ _ _ _ _ Hm with "Hm Hmethod").
      iIntros "Hm Hmethod". indexed_jump.
      iApply (wps_concat_invoke _ _ _ _ _ _ _ true _ _ _ Φ Ha Hb Hm
        with "Ha Hb Hm Hinres Hmethod (Hnext Htype Htable)").
      iIntros (v) "Ha Hb Hm Hinres HΦ". rewrite /pair_post /indexed_locals /=. by iFrame.
    - iDestruct "Hmethod" as "[Hmissing Hmethod]".
      iApply (wps_concat_test m table true None _ _ _ _ _ Hm with "Hm Hmissing").
      iIntros "Hm Hmissing". indexed_jump. indexed_jump.
      iApply (wps_concat_test m table false (Some fn) _ _ _ _ _ Hm with "Hm Hmethod").
      iIntros "Hm Hmethod". indexed_jump.
      iApply (wps_concat_invoke _ _ _ _ _ _ _ false _ _ _ Φ Ha Hb Hm
        with "Ha Hb Hm Hres Hmethod [Htype Htable Hmissing Hnext]").
      { iIntros "Hmethod". by iApply ("Hnext" with "Htype Htable [$Hmissing $Hmethod]"). }
      iIntros (v) "Ha Hb Hm Hres HΦ". rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.
End Dispatch.
