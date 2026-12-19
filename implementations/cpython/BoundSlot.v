From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch TruthCode TruthOps BufferMethods
  VectorDispatchFrame VectorDictFrame VectorFields MakeTpCallFrame MakeTpCall
  BoundCallFrame BoundCall BoundGuard.

Local Open Scope string_scope.

Section Slot.
  Context `{!refinedcG Σ}.
  Variable mt : mt_symbols.

  Definition bc_step t p a k target (Φ : val -> iProp Σ) :=
    match target with
    | None => (WP call_pair (mt_invalid mt) t p {{ _, Φ (val_of_loc NULL_loc) }})%I
    | Some fn => bc_guard mt t p a k fn Φ
    end.

  Definition bc_slot_access t p a k Φ :=
    (∃ typ target, mt_slot p typ target ∗
       (mt_slot p typ target -∗ bc_step t p a k target Φ))%I.

  (* The type read follows the failed vector selection. Both a missing
     feature flag and a NULL vector function can lead here. *)
  Lemma bc_read_slot dict vector t p a k Φ :
    fntbl_entry (mt_type mt) impl_Py_TYPE -∗ bc_slot_access t p a k Φ -∗
    bc_fallback mt dict vector t p a k Φ.
  Proof.
    iIntros "#Htype (%typ & %target & (Hobj & Hslot) & Hclose)"
      (f Hl) "(Ht & Hp & Ha & Hk) (Hr & Hfn & Hvector)".
    pose proof Hl as [Ht [Hp _]].
    vd_jump. wps_bind.
    iPoseProof (read_type_member "tp_call" (mt_type mt) (bc_callable f) p typ
      (pointer target) ltac:(by eexists) Hp with "Htype") as "#Hread".
    iApply ("Hread" with "[$Hp $Hobj $Hslot]"). iIntros "((Hp & Hobj) & Hslot)".
    iDestruct ("Hclose" with "[$Hobj $Hslot]") as "Hnext".
    iApply (wps_store _ _ _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hfn". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hf with "Hfn"). iIntros "Hfn".
    destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. vd_jump.
      by iApply (wps_bc_guard _ _ _ _ _ _ _ _ fn _ Hl Hf
        with "[$Ht $Hp $Ha $Hk] Hr Hfn Hvector Hnext").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. vd_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_wand with "Hnext"). iIntros (ignored) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return.
      iPoseProof (bc_forget f t p a k Hl with "[$Ht $Hp $Ha $Hk]") as "Hinputs".
      iPoseProof (forget_pointer _ _ Hf with "Hfn") as "Hfn". by iFrame.
  Qed.

  Theorem wp_bound_fallback dict vector env api t p a k info Φ :
    bc_entries mt dict vector env api -∗ fntbl_entry (mt_type mt) impl_Py_TYPE -∗
    vector_fields p None info -∗
    (vector_fields p None info -∗ bc_slot_access t p a k Φ) -∗
    WP bc_call api t p a k {{ Φ }}.
  Proof.
    iIntros "Hcode Htype Hfields Hclose".
    iApply (wp__PyObject_Call with "Hcode"). iExists None, info. iFrame "Hfields".
    iIntros "Hfields". by iApply (bc_read_slot with "Htype (Hclose Hfields)").
  Qed.
End Slot.
