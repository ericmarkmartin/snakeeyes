From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack StackPair.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  FeatureSizes SetSize CFunctionClass CapsuleCode.
From SnakeEyes.CPython Require Export CapsuleAccess.

Local Open Scope string_scope.

Record capsule_service := CapsuleService {
  cap_base : loc;
  cap_type : loc;
  cap_exact : loc;
  cap_check : loc;
  cap_value_error : loc;
  cap_set_error : loc
}.

Definition cap_first_guard e (a : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) (IntOp i32) (Val (i2v 0 i32)))
      (use{PtrOp} (Val a))%E)
    (negative_test (type_test (cap_exact e) (cap_base e) (object_arg a))).

Definition cap_guard e (message a : loc) :=
  negative_test (type_test (cap_check e) message (use{PtrOp} (Val a))%E).

Ltac cap_pair_jump :=
  iApply wps_goto; [by rewrite /pair_local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Ltac cap_local_jump :=
  iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Legal.
  Context `{!refinedcG Σ}.

  Definition capsule_checks e : iProp Σ :=
    (fntbl_entry (cap_type e) impl_Py_TYPE ∗
      fntbl_entry (cap_exact e) (impl_Py_IS_TYPE (cap_type e)) ∗
      fntbl_entry (cap_check e)
        (impl__is_legal_capsule (cap_base e) (cap_value_error e)
          (cap_set_error e) (cap_exact e)))%I.

  Definition cap_type_view_at mode e p :=
    (cap_header mode p (cap_base e) ∗ alloc_alive_loc (cap_base e) ∗
      loc_in_bounds (cap_base e) 0)%I.

  Definition legal_at mode e p payload :=
    (cap_type_view_at mode e p ∗ cap_word mode p "pointer" payload ∗
      loc_in_bounds payload 0)%I.

  Definition cap_type_view := cap_type_view_at BorrowCapsule.
  Definition cap_field := cap_word BorrowCapsule.
  Definition legal := legal_at BorrowCapsule.

  Lemma read_cap_member a p name v :
    has_layout_loc a void* -> is_Some (index_of struct_capsule.(sl_members) name) ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ cap_field p name v) (cap_member a name) v.
  Proof. apply (read_cap_word BorrowCapsule). Qed.

  (* The cast is the front end's representation of !p. *)
  Lemma read_is_null a p :
    has_layout_loc a void* -> □ wp_if_precond p -∗
    reads_flag (a ↦ val_of_loc p)
      (BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) (IntOp i32) (Val (i2v 0 i32)))
        (use{PtrOp} (Val a))%E)
      (bool_decide (p = NULL_loc)).
  Proof.
    iIntros (Ha) "#Hp !>". iIntros (Φ) "Ha HΦ".
    iApply wp_left_operand. iApply wp_cast_int_null; first done. iNext.
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_null_left with "Hp"). iApply ("HΦ" with "[] Ha").
    by rewrite i2v_bool_Some.
  Qed.

  Lemma read_cap_exact_at mode e a p :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ cap_type_view_at mode e p)
      (type_test (cap_exact e) (cap_base e) (object_arg a)) true.
  Proof.
    iIntros (Ha) "(#Htype & #His & _)".
    iApply flag_type_test; first by iApply read_cast; iApply read_local.
    have Heq : same_type (cap_base e) (cap_base e) = true
      by rewrite /same_type bool_decide_true.
    iPoseProof (read_cap_type mode _ p (cap_base e) with "Htype") as "#Hread".
    iPoseProof (read_Py_IS_TYPE_from _ _ p (cap_base e) (cap_base e) _
      (alloc_alive_loc (cap_base e) ∗ loc_in_bounds (cap_base e) 0)%I
      with "[] [] Hread His") as "#H"; [by iIntros "!> [$ $]"|by iIntros "!> [$ $]"|].
    by iEval (rewrite Heq) in "H".
  Qed.

  Lemma read_cap_first_guard_at mode e a p :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ cap_type_view_at mode e p) (cap_first_guard e a) false.
  Proof.
    iIntros (Ha) "#Hcheck". iApply (flag_or _ _ _ false false).
    - iIntros "!>" (Φ) "[Ha Hview] HΦ".
      iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hview" as "[Hobj _]". by iApply (header_bounds with "Hobj"). }
      iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[id Hid].
      iPoseProof (read_is_null a p Ha with "[]") as "#Hnull".
      { iModIntro. by iApply wp_if_precond_alloc. }
      iApply ("Hnull" with "Ha"). iIntros (v Hv) "Ha".
      rewrite bool_decide_false in Hv; last by intros ->.
      by iApply ("HΦ" with "[] [$Ha $Hview]").
    - iApply (flag_negate _ _ true). by iApply (read_cap_exact_at with "Hcheck").
  Qed.

  (* Success establishes no new ownership. Both the class test and the
     payload check return the borrowed fields and the live class token. *)
  Lemma read_is_legal_at mode e p payload msg :
    capsule_checks e -∗
    reads_flag (legal_at mode e p payload) (call_pair (cap_check e) p msg) true.
  Proof.
    iIntros "#Hcheck !>" (Φ) "(Hobj & Hptr & #Hx) HΦ".
    iPoseProof "Hcheck" as "(_ & _ & #Hfn)".
    iApply (wp_pair_local void* "op" "invalid_capsule" "capsule" with "Hfn");
      [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm".
    cap_pair_jump. wps_bind.
    iPoseProof (read_cap_first_guard_at mode e a p Ha with "Hcheck") as "#Htest".
    iApply ("Htest" with "[$Ha $Hobj]"). iIntros (v Hv) "[Ha Hobj]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_pair_jump. cap_pair_jump.
    wps_bind.
    iPoseProof (read_local a p Ha) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iPoseProof (read_cap_word mode m p "pointer" payload Hm ltac:(by eexists)) as "#Hfield".
    iApply ("Hfield" with "[$Hm $Hptr]"). iIntros "[Hm Hptr]".
    iApply (wp_test_nonnull with "Hx").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. cap_pair_jump. cap_pair_jump.
    iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hm"; first by iApply (forget_pointer with "Hm").
    by iApply ("HΦ" with "[] [$Hobj $Hptr $Hx]").
  Qed.

  Lemma read_cap_guard_at mode e a p payload msg :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ legal_at mode e p payload) (cap_guard e msg a) false.
  Proof.
    iIntros (Ha) "#Hchecks". iApply (flag_negate _ _ true).
    iApply flag_type_test; first by iApply read_local. by iApply read_is_legal_at.
  Qed.
  Lemma read_cap_exact e a p :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ cap_type_view e p)
      (type_test (cap_exact e) (cap_base e) (object_arg a)) true.
  Proof. apply (read_cap_exact_at BorrowCapsule). Qed.

  Lemma read_cap_first_guard e a p :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ cap_type_view e p) (cap_first_guard e a) false.
  Proof. apply (read_cap_first_guard_at BorrowCapsule). Qed.

  Lemma read_is_legal e p payload msg :
    capsule_checks e -∗
    reads_flag (legal e p payload) (call_pair (cap_check e) p msg) true.
  Proof. apply (read_is_legal_at BorrowCapsule). Qed.

  Lemma read_cap_guard e a p payload msg :
    has_layout_loc a void* -> capsule_checks e -∗
    reads_flag (a ↦ val_of_loc p ∗ legal e p payload) (cap_guard e msg a) false.
  Proof. apply (read_cap_guard_at BorrowCapsule). Qed.
End Legal.
