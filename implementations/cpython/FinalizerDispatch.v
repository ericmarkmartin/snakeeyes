From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferMethods TupleUnique
  FinalizerCode FinalizerGate FinalizerTail.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition finalizer_resources (P : iProp Σ) p t target flags k :=
    (P ∗ finalize_slot t target ∗
      if present target then finalizer_flags p t flags k else emp)%I.

  Definition finalizer_view p t target flags k :=
    finalizer_resources (object_type p t) p t target flags k.

  (* A read fraction suffices for dispatch. A caller about to free
     the block can instead keep its full writable type word. *)
  Definition finalizer_type_reader e p t (P : iProp Σ) :=
    (fntbl_entry (fz_type e) impl_Py_TYPE -∗
      ∀ a, ⌜has_layout_loc a void*⌝ -∗
        reads_ptr (a ↦ val_of_loc p ∗ P) (receiver_type (fz_type e) a) t)%I.

  Lemma finalizer_borrow e p t :
    ⊢ finalizer_type_reader e p t (object_type p t).
  Proof.
    iIntros "Htype" (a Ha).
    by iApply (read_counted_type _ _ _ _ Ha with "Htype").
  Qed.

  Definition finalizer_action p t (target : option addr) flags k (Q : iProp Σ) :=
    match target with
    | None => Q
    | Some fn =>
        if skip_finalizer flags k then Q else
          (WP call_ptr (fn_loc fn) p {{ _, finalizer_return p t Q }})%I
    end.

  (* Load tp_finalize twice when called. Return the entire borrowed
     view to the callback, including its own slot, before invoking it. *)
  Theorem wp_PyObject_CallFinalizer_with api e p t target flags k Q P :
    finalizer_type_reader e p t P -∗
    finalize_entries api e -∗ finalizer_resources P p t target flags k -∗
    (finalizer_resources P p t target flags k -∗ finalizer_action p t target flags k Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hread (Hapi & #Htype & #Htest & #Hhead & #Hbit & Hmark) (Hp & Hslot & Hflags) Hcall".
    iApply (wp_one_local "self" "tp" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". fold (finalize_blocks e a b).
    finalize_jump. wps_bind.
    iSpecialize ("Hread" with "Htype").
    iPoseProof ("Hread" $! a with "[]") as "#Hget"; first done.
    iApply ("Hget" with "[$Ha $Hp]"). iIntros "[Ha Hp]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb".
    iPoseProof (read_local b t Hb) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_finalize" (pointer target)
      ltac:(by eexists) with "Hlocal") as "#Hload".
    wps_bind. iApply wp_left_operand. iApply ("Hload" with "[$Hb $Hslot]").
    iIntros "[Hb Hslot]".
    destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. finalize_jump. finalize_jump.
      iPoseProof (read_finalized_test e a b p t flags k Ha Hb with "Htest Hhead Hbit") as "#Hcheck".
      wps_bind. iApply ("Hcheck" with "[$Ha $Hb $Hflags]").
      iIntros (v Hv) "(Ha & Hb & Hflags)". iApply wps_if; first exact Hv.
      rewrite /finalizer_action. destruct (skip_finalizer flags k).
      + finalize_jump. iApply (wps_finalize_done with "Ha Hb"); [done|done|].
        by iApply ("Hcall" with "[$Hp $Hslot $Hflags]").
      + finalize_jump.
        iApply (wps_finalize_invoke _ _ _ _ _ _ _ Ha Hb with "Htest Hhead Hmark Ha Hb Hslot").
        iIntros "Hslot". by iApply ("Hcall" with "[$Hp $Hslot $Hflags]").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. finalize_jump.
      iApply (wps_finalize_done with "Ha Hb"); [done|done|].
      by iApply ("Hcall" with "[$Hp $Hslot]").
  Qed.
  Theorem wp_PyObject_CallFinalizer api e p t target flags k Q :
    finalize_entries api e -∗ finalizer_view p t target flags k -∗
    (finalizer_view p t target flags k -∗ finalizer_action p t target flags k Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hapi Hview Hcall".
    iApply (wp_PyObject_CallFinalizer_with with "[] Hapi Hview Hcall").
    iApply finalizer_borrow.
  Qed.
End Dispatch.
