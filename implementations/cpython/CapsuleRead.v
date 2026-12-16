From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack StackPair.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  FeatureSizes SetSize CFunctionClass CapsuleCode CapsuleCheck.

Local Open Scope string_scope.

Inductive cap_attr := CapName | CapDestructor | CapContext.

Definition cap_attr_name field :=
  match field with CapName => "name" | CapDestructor => "destructor" | CapContext => "context" end.

Definition cap_getter field msg check :=
  match field with
  | CapName => impl_PyCapsule_GetName
  | CapDestructor => impl_PyCapsule_GetDestructor
  | CapContext => impl_PyCapsule_GetContext
  end msg check.

(* Three CPython bodies have one checked control-flow graph, including
   the early return on error. The exact field is selected by conversion. *)
Definition cap_getter_graph field (msg check : loc) : function := {|
  f_args := [("op", void*)]; f_local_vars := [("capsule", void*)]; f_init := "#0";
  f_code := (
    <[ "#0" :=
      if{IntOp i32, Some "#1"}:
        negative_test (type_test check msg (use{PtrOp} "op"))
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" :=
      "capsule" <-{ PtrOp } UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "op") ;
      Return (use{PtrOp} ((!{PtrOp} "capsule") at{struct_capsule} (cap_attr_name field)))
    ]> $
    <[ "#2" := Return (Val NULL_loc) ]> $
    <[ "#3" := Goto "#1" ]> $∅)%E
|}.

Lemma cap_getter_shape field msg check :
  cap_getter field msg check = cap_getter_graph field msg check.
Proof. by destruct field. Qed.

Definition cap_pointer_body e wrong msg matches :=
  impl_PyCapsule_GetPointer (cap_value_error e) wrong msg (cap_set_error e) (cap_check e) matches.

Section Reading.
  Context `{!refinedcG Σ}.

  (* The field may hold NULL, which is a successful result. *)
  Lemma read_cap_getter_at mode e api field msg p payload value :
    fntbl_entry api (cap_getter field msg (cap_check e)) -∗ capsule_checks e -∗
    reads_ptr (legal_at mode e p payload ∗ cap_word mode p (cap_attr_name field) value)
      (call_ptr api p) value.
  Proof.
    rewrite cap_getter_shape.
    iIntros "#Hapi #Hcheck !>" (Φ) "[Hlegal Hfield] HΦ".
    iApply (wp_one_local "op" "capsule" with "Hapi"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". cap_local_jump.
    wps_bind. iPoseProof (read_cap_guard_at mode e a p payload msg Ha with "Hcheck") as "#Hguard".
    iApply ("Hguard" with "[$Ha $Hlegal]"). iIntros (v Hv) "[Ha Hlegal]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_local_jump. cap_local_jump.
    wps_bind. iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind.
    iPoseProof (read_cap_word mode m p (cap_attr_name field) value Hm) as "#Hread".
    { destruct field; by eexists. }
    iApply ("Hread" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hm"; first by iApply (forget_pointer with "Hm").
    by iApply ("HΦ" with "[$Hlegal $Hfield]").
  Qed.

  (* A NULL first argument short-circuits both the second truth test
     and strcmp. The final pointer equality is still evaluated. *)
  Lemma read_cap_null_name api strcmp name :
    fntbl_entry api (impl_name_matches strcmp) -∗ □ wp_if_precond name -∗
    reads_flag emp (call_pair api NULL_loc name) (bool_decide (name = NULL_loc)).
  Proof.
    iIntros "#Hfn #Hname !>" (Φ) "_ HΦ".
    iApply (wp_type_pair_named "name1" "name2" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". cap_local_jump. wps_bind.
    iPoseProof (read_is_null a NULL_loc Ha with "[]") as "#Hnull".
    { iModIntro. iApply wp_if_precond_null. }
    iEval (rewrite bool_decide_true //) in "Hnull".
    rewrite /LogicalOr. iApply (flag_branch with "Hnull Ha"). iIntros "Ha".
    iApply @wp_value. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    cap_local_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_null_left with "Hname"). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iApply ("HΦ" with "[] []"); last done. by rewrite i2v_bool_Some.
  Qed.

  (* The validator checks exactly the stored payload which the final
     expression reads again. Name comparison borrows its own resources. *)
  Lemma read_cap_pointer_at mode e api wrong msg matches p x q name R :
    fntbl_entry api (cap_pointer_body e wrong msg matches) -∗ capsule_checks e -∗
    reads_flag R (call_pair matches q name) true -∗
    reads_ptr (legal_at mode e p x ∗ cap_word mode p "name" name ∗ R) (call_pair api p q) x.
  Proof.
    iIntros "#Hapi #Hcheck #Hname !>" (Φ) "(Hlegal & Hfield & HR) HΦ".
    iApply (wp_pair_local void* "op" "name" "capsule" with "Hapi"); [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". cap_pair_jump.
    wps_bind. iPoseProof (read_cap_guard_at mode e a p x msg Ha with "Hcheck") as "#Hguard".
    iApply ("Hguard" with "[$Ha $Hlegal]"). iIntros (v Hv) "[Ha Hlegal]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_pair_jump. cap_pair_jump.
    wps_bind. iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind.
    iPoseProof (read_cap_word mode m p "name" name Hm ltac:(by eexists)) as "#Hlabel".
    iPoseProof (read_local b q Hb) as "#Harg".
    iPoseProof (flag_call_pair _ _ R _ _ matches q name true with "Harg Hlabel Hname") as "#Hsame".
    iPoseProof (flag_negate with "Hsame") as "#Hfail".
    iApply ("Hfail" with "[$Hb $Hm $Hfield $HR]").
    iIntros (u Hu) "([Hb Hmfield] & HR)". iDestruct "Hmfield" as "[Hm Hfield]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hu). cap_pair_jump. cap_pair_jump.
    iDestruct "Hlegal" as "(Htype & Hptr & Hbound)".
    wps_bind. iPoseProof (read_cap_word mode m p "pointer" x Hm ltac:(by eexists)) as "#Hread".
    iApply ("Hread" with "[$Hm $Hptr]"). iIntros "[Hm Hptr]".
    iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hm"; first by iApply (forget_pointer with "Hm").
    iApply "HΦ". by iFrame.
  Qed.
  Lemma read_cap_getter e api field msg p payload value :
    fntbl_entry api (cap_getter field msg (cap_check e)) -∗ capsule_checks e -∗
    reads_ptr (legal e p payload ∗ cap_field p (cap_attr_name field) value)
      (call_ptr api p) value.
  Proof. apply (read_cap_getter_at BorrowCapsule). Qed.

  Lemma read_cap_pointer e api wrong msg matches p x q name R :
    fntbl_entry api (cap_pointer_body e wrong msg matches) -∗ capsule_checks e -∗
    reads_flag R (call_pair matches q name) true -∗
    reads_ptr (legal e p x ∗ cap_field p "name" name ∗ R) (call_pair api p q) x.
  Proof. apply (read_cap_pointer_at BorrowCapsule). Qed.
End Reading.
