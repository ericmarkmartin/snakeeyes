From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Unary Reference Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch BufferMethods BufferFillOwner
  CFunctionNewCode CFunctionFrame CFunctionStorage CFunctionWrite.

Local Open Scope string_scope.

Section Allocate.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.

  (* The two allocations differ in the selected type object, local slot
     and continuation labels. Both return immediately on exhaustion. *)
  Lemma wps_allocate_slot_once blocks Φ e b c w (l : loc) join failure success :
    method_check b = Accepted c ->
    new_storage_once m runtime untracked e b c w -∗ l ↦|void*| -∗
    ((temporary l (Some NULL_loc) -∗ constructor_error m runtime b w -∗
       WPs Goto failure {{ blocks, Φ }}) ∧
     (∀ p, temporary l (Some p) -∗ fresh_method e c p -∗
       untracked w c p -∗ runtime w None -∗ WPs Goto success {{ blocks, Φ }})) -∗
    WPs (Val l <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
           (Call (Val (gc_new e)) [Val (allocation_type e c)]);
         if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val l)) (Val NULL_loc)
         then Goto failure else Goto success) {{ blocks, Φ }}.
  Proof.
    iIntros (Hcheck) "Hcall Hl Hnext". wps_bind. iApply wp_operand.
    iApply (wp_wand with "Hcall").
    iIntros (v) "[[-> Herr]|Hobj]".
    - iDestruct "Herr" as (err after Herror) "Hw". iDestruct "Hnext" as "[Hfail _]".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hl"); first apply val_of_loc_n_length.
      iIntros (Hl) "Hl". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply ("Hfail" with "[$Hl]"); first done.
      by iApply (allocation_error _ _ _ _ _ _ _ Hcheck Herror with "Hw").
    - iDestruct "Hobj" as (p) "(-> & Hgc & Hobj & Hw)". iDestruct "Hnext" as "[_ Hsuccess]".
      iDestruct "Hobj" as "(%Hnz & Htype & Hblank & Hclass)".
      iDestruct (field_bounds with "Htype") as "#Hb".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hl"); first apply val_of_loc_n_length.
      iIntros (Hl) "Hl". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
      iApply (wp_test_nonnull with "Hb"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hsuccess" $! p with "[$Hl] [$Htype $Hblank $Hclass] Hgc Hw").
  Qed.

  Lemma wps_allocate_slot blocks Φ e b c w (l : loc) join failure success :
    method_check b = Accepted c ->
    new_storage m runtime untracked e -∗ runtime w None -∗ l ↦|void*| -∗
    ((temporary l (Some NULL_loc) -∗ constructor_error m runtime b w -∗
       WPs Goto failure {{ blocks, Φ }}) ∧
     (∀ p, temporary l (Some p) -∗ fresh_method e c p -∗
       untracked w c p -∗ runtime w None -∗ WPs Goto success {{ blocks, Φ }})) -∗
    WPs (Val l <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
           (Call (Val (gc_new e)) [Val (allocation_type e c)]);
         if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val l)) (Val NULL_loc)
         then Goto failure else Goto success) {{ blocks, Φ }}.
  Proof.
    iIntros (Hcheck) "#Hnew Hw Hl Hnext".
    iPoseProof ("Hnew" $! b c w with "[] Hw") as "Hcall"; first done.
    by iApply (wps_allocate_slot_once _ _ _ _ _ _ _ _ _ _ Hcheck with "Hcall Hl Hnext").
  Qed.

  Definition method_return e frame a b w :=
    (method_post frame (constructor_result m runtime receiver edge tracked e a b w)).

  Lemma wps_install_class e frame a b x p w :
    method_layout frame -> method_check b = Accepted DefiningClass -> defining_class b = Some x ->
    class_clone runtime receiver edge e -∗ owner_clone runtime receiver edge (method_xnewref e) -∗
    track_storage runtime untracked tracked e -∗
    method_stack frame a (Some p) (Some NULL_loc) (Some (vector_entry e DefiningClass)) -∗
    method_inputs receiver a b -∗ fresh_method e DefiningClass p -∗
    untracked w DefiningClass p -∗ runtime w None -∗
    WPs Goto "#5" {{ method_blocks e frame, method_return e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck Hcls) "#Hclass #Hclone #Htrack
      ((Hd & Hs & Hm & Hc) & [%Hom Hom] & Hop & Hvec)
      (Hself & Hmodule & Hcls) (%Hnz & Htype & Hblank & #Hb & Hfield) Hgc Hw".
    pose proof Hl as (_ & _ & _ & Hc).
    method_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ (arg_class a) Hc) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros "Hc".
    iEval (rewrite Hcls) in "Hcls".
    iApply (wp_wand with "(Hclass Hcls Hw)"). iIntros (v) "(-> & Hcls & Howned & Hw)".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_method_store _ _ _ p struct_cmethod "mm_class" (p +ₗ 56)
      (arg_class a) _ _ Hom with "Hb Hom Hfield"); [by eexists|done|done|].
    iIntros "Hom Hfield". wps_bind.
    iPoseProof (read_local _ p Hom) as "#Hlocal2".
    iPoseProof (read_cast with "Hlocal2") as "#Hcast2".
    iApply ("Hcast2" with "Hom"). iIntros "Hom".
    iPoseProof (forget_temporary (temporary_function frame) (Some NULL_loc) with "Hop") as "Hop".
    iApply (wps_store _ _ _ PtrOp with "Hop"); first apply val_of_loc_n_length.
    iIntros (Hop) "Hop".
    iApply (wps_write_function _ _ _ _ _ _ _ _ _ _ _ (Some p) _ _ Hl Hcheck Hnz
      with "Hclone Htrack [$Hd $Hs $Hm $Hc $Hom $Hop $Hvec] [$Hself $Hmodule Hcls]
        [Howned] Htype Hblank [$Hb $Hfield] Hgc Hw"); first done.
    all: by rewrite Hcls.
  Qed.

  Lemma wps_allocate_method e frame a b x w :
    method_layout frame -> method_check b = Accepted DefiningClass -> defining_class b = Some x ->
    new_storage m runtime untracked e -∗ track_storage runtime untracked tracked e -∗
    class_clone runtime receiver edge e -∗ owner_clone runtime receiver edge (method_xnewref e) -∗
    method_stack frame a None (Some NULL_loc) (Some (vector_entry e DefiningClass)) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WPs Goto "#4" {{ method_blocks e frame, method_return e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck Hcls) "#Hnew #Htrack #Hclass #Hclone (Hargs & Hom & Hop & Hvec) Hinputs Hw".
    method_jump.
    iApply (wps_allocate_slot _ _ e b DefiningClass w _ (Some "#5") "#6" "#7" Hcheck
      with "Hnew Hw Hom"). iSplit.
    - iIntros "Hom Herr". method_jump. iApply wps_return.
      iApply (finish_method _ a (Some NULL_loc) (Some NULL_loc) (Some (vector_entry e DefiningClass))
        _ _ Hl with "[$Hargs $Hom $Hop $Hvec]").
      iFrame "Hinputs". iLeft. by iFrame.
    - iIntros (p) "Hom Hfresh Hgc Hw". method_jump.
      by iApply (wps_install_class _ _ _ _ _ _ _ Hl Hcheck Hcls
        with "Hclass Hclone Htrack [$Hargs $Hom $Hop $Hvec] Hinputs Hfresh Hgc Hw").
  Qed.

  Lemma wps_allocate_function_once e frame a b c w :
    method_layout frame -> method_check b = Accepted c ->
    c ≠ DefiningClass -> defining_class b = None ->
    new_storage_once m runtime untracked e b c w -∗ track_storage runtime untracked tracked e -∗
    owner_clone runtime receiver edge (method_xnewref e) -∗
    method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
    method_inputs receiver a b -∗
    WPs Goto "#11" {{ method_blocks e frame, method_return e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck Hordinary Hcls) "Hnew #Htrack #Hclone (Hargs & Hom & Hop & Hvec) Hinputs".
    iPoseProof (forget_temporary (temporary_function frame) (Some NULL_loc) with "Hop") as "Hop".
    have Htype : allocation_type e c = ordinary_type e by destruct c.
    method_jump. rewrite /AddrOf -Htype.
    iApply (wps_allocate_slot_once _ _ e b c w _ None "#12" "#13" Hcheck with "Hnew Hop"). iSplit.
    - iIntros "Hop Herr". method_jump. iApply wps_return.
      iApply (finish_method _ a None (Some NULL_loc) (Some (vector_entry e c))
        _ _ Hl with "[$Hargs $Hom $Hop $Hvec]").
      iFrame "Hinputs". iLeft. by iFrame.
    - iIntros (p) "Hop (%Hnz & Htype & Hblank & _) Hgc Hw". method_jump.
      iDestruct "Hinputs" as "(Hself & Hmodule & Hcls)".
      iEval (rewrite Hcls) in "Hcls". iDestruct "Hcls" as %Hnull.
      iApply (wps_write_function _ _ _ _ _ _ _ _ _ _ _ None _ _ Hl Hcheck Hnz
        with "Hclone Htrack [$Hargs $Hom $Hop $Hvec] [$Hself $Hmodule] []
              Htype Hblank [] Hgc Hw").
      + by rewrite Hcls.
      + by rewrite Hcls.
      + by destruct c.
  Qed.

  Lemma wps_allocate_function e frame a b c w :
    method_layout frame -> method_check b = Accepted c ->
    c ≠ DefiningClass -> defining_class b = None ->
    new_storage m runtime untracked e -∗ track_storage runtime untracked tracked e -∗
    owner_clone runtime receiver edge (method_xnewref e) -∗
    method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WPs Goto "#11" {{ method_blocks e frame, method_return e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck Hordinary Hcls) "#Hnew Htrack Hclone Hstack Hinputs Hw".
    iPoseProof ("Hnew" $! b c w with "[] Hw") as "Hcall"; first done.
    by iApply (wps_allocate_function_once _ _ _ _ _ _ Hl Hcheck Hordinary Hcls
      with "Hcall Htrack Hclone Hstack Hinputs").
  Qed.
End Allocate.
