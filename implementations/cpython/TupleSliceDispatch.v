From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Slices.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck FeatureSizes BufferMethods
  DiagnosticCall TupleSliceFrame.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bad_slice e := internal_error (cut_bad e) (cut_file e) (i2v 435 i32).

Definition reject_slice (p : loc) flags :=
  if decide (p = NULL_loc) then true else negb (feature flags (1 ≪ 26)).

Definition slice_gate e (a : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc))
    (lacks_feature (cut_feature e) (cut_type e) 26 a).

Section Dispatch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition slice_receiver p t flags :=
    (if decide (p = NULL_loc) then emp else object_type p t ∗ type_flags t flags)%I.

  Definition slice_gate_entries e :=
    (fntbl_entry (cut_type e) TupleSliceCode.impl_Py_TYPE ∗
     fntbl_entry (cut_feature e) TupleSliceCode.impl_PyType_HasFeature)%I.

  Lemma read_slice_gate e a p t flags :
    has_layout_loc a void* -> slice_gate_entries e -∗
    reads_flag (a ↦ val_of_loc p ∗ slice_receiver p t flags) (slice_gate e a) (reject_slice p flags).
  Proof.
    intros Ha. iIntros "[#Htype #Hfeature] !>" (Φ) "[Ha Hp] Hnext".
    rewrite /slice_gate /LogicalOr. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". wp_bind.
    rewrite /slice_receiver /reject_slice. destruct (decide (p = NULL_loc)) as [->|Hlive].
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply @wp_value. by iApply ("Hnext" with "[] [$Ha]").
    - iDestruct "Hp" as "[Hp Hflags]". iPoseProof (field_bounds with "Hp") as "#Hb".
      iApply (wp_test_nonnull with "Hb"). iApply (wp_if_int _ _ _ _ _ 0); first done.
      iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 26 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeature Hget") as "#Hread".
      iPoseProof (flag_negate with "Hread") as "#Hneg".
      iApply (flag_branch with "Hneg [$Ha $Hp $Hflags]").
      iIntros "((Ha & Hp) & Hflags)".
      destruct (negb (feature flags (1 ≪ 26))); iApply @wp_value;
        by iApply ("Hnext" with "[] [$Ha $Hp $Hflags]").
  Qed.

  Definition slice_branch e p flags iv jv Φ :=
    (if reject_slice p flags then WP bad_slice e {{ _, Φ (val_of_loc NULL_loc) }}
     else WP slice_expr (cut_helper e) (p,iv,jv) {{ Φ }})%I.

  Theorem wp_PyTuple_GetSlice e api p t flags iv jv i j Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry api (get_slice_body e) -∗ slice_gate_entries e -∗
    slice_receiver p t flags -∗
    (slice_receiver p t flags -∗ slice_branch e p flags iv jv Φ) -∗
    WP slice_expr api (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj) "Hapi Hentries Hview Hnext".
    iApply (wp_bounds_frame (get_slice_body e) "op" "i" "j" _ _ _ _ _ _ _
      eq_refl eq_refl eq_refl Hi Hj with "Hapi").
    iIntros (f Hf) "(Ha & Hb & Hc)".
    iPoseProof (read_slice_gate e (bf_self f) p t flags (proj1 Hf) with "Hentries") as "#Hread".
    cut_jump. wps_bind. iApply ("Hread" with "[$Ha $Hview]").
    iIntros (v Hv) "[Ha Hview]". iSpecialize ("Hnext" with "Hview").
    rewrite /slice_branch. destruct (reject_slice p flags).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. cut_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. rewrite /AddrOf.
      iApply @wp_value. iApply @wp_value.
      iApply (wp_wand with "Hnext"). iIntros (r) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      by iApply (close_bounds _ _ _ _ _ _ _ _ Hf Hi Hj with "[$Ha $Hb $Hc] HΦ").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. cut_jump. cut_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local (bf_self f) p (proj1 Hf)) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ (proj1 (proj2 Hf)) Hi with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ (proj2 (proj2 Hf)) Hj with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hnext"). iIntros (r) "HΦ". iApply wps_return.
      by iApply (close_bounds _ _ _ _ _ _ _ _ Hf Hi Hj with "[$Ha $Hb $Hc] HΦ").
  Qed.
End Dispatch.
