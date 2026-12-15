From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Status Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck BufferMethods GCObserveCode GCObserveBits.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record participation_env := ParticipationEnv {
  participation : loc;
  has_gc : loc;
  load_type : loc
}.

Definition have_gc flags := feature flags 16384.

Lemma participation_layout :
  ly_size struct__typeobject = ly_size ProtocolCode.struct__typeobject /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat /\
  offset_of (sl_members struct__typeobject) "tp_is_gc" = Some 328%nat.
Proof. done. Qed.

Section Inquiry.
  Context `{!refinedcG Σ}.

  Definition participation_entries e :=
    (fntbl_entry (participation e) (impl__PyObject_IS_GC (has_gc e) (load_type e)) ∗
     fntbl_entry (has_gc e) ProtocolCode.impl_PyType_HasFeature ∗
     fntbl_entry (load_type e) impl_Py_TYPE)%I.

  Definition inquiry_view p t flags target :=
    (object_type p t ∗ type_flags t flags ∗
     if have_gc flags then ptr_field t struct__typeobject "tp_is_gc" (pointer target)
     else emp)%I.

  Definition inquiry_action p flags target (R : bool -> iProp Σ) :=
    if have_gc flags then
      match target with
      | None => R true
      | Some a => (WP call_ptr (fn_loc a) p {{ r,
          ∃ n, ⌜val_to_Z r i32 = Some n⌝ ∗ R (bool_decide (n ≠ 0)) }})%I
      end
    else R false.

  Definition inquiry_post (R : bool -> iProp Σ) v :=
    (∃ b, ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗ R b)%I.

  Definition gc_probe p R :=
    (∃ t flags target, inquiry_view p t flags target ∗
      (inquiry_view p t flags target -∗ inquiry_action p flags target R))%I.

  (* Both of the slot loads precede the callback. The continuation recovers
     the borrowed object and type fields before the callback can run. *)
  Lemma wp_gc_participation e p R :
    participation_entries e -∗ gc_probe p R -∗
    WP call_ptr (participation e) p {{ inquiry_post R }}.
  Proof.
    iIntros "(#Hfn & #Hfeature & #Htype) Hprobe".
    iDestruct "Hprobe" as (t flags target) "[Hview Hnext]".
    iEval (rewrite /inquiry_view /inquiry_action) in "Hnext".
    iDestruct "Hview" as "(Hobj & Hflags & Hslot)".
    iApply (wp_one_local "obj" "type" with "Hfn"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". iApply wps_goto.
    { by rewrite /local_blocks lookup_fmap /=. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iApply ("Hget" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind.
    iPoseProof (read_local b t Hb) as "#Hlocal".
    iPoseProof (read_feature_bit _ _ _ t flags 14 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hlocal") as "#Hbit".
    rewrite /LogicalAnd. iApply (flag_branch with "Hbit [$Hb $Hflags]").
    iIntros "[Hb Hflags]".
    change (feature flags (1 ≪ 14)) with (have_gc flags).
    destruct (have_gc flags) eqn:Hgc.
    2: { iApply @wp_value. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iExists false. iSplit; first done. by iApply ("Hnext" with "[$Hobj $Hflags]"). }
    iPoseProof (read_field _ _ _ struct__typeobject "tp_is_gc" (pointer target)
      ltac:(by eexists) with "Hlocal") as "#Hslotread".
    rewrite /LogicalOr.
    match goal with |- context [BinOp (EqOp i32) PtrOp PtrOp ?x _] => set check := x end.
    wp_bind. subst check.
    iApply ("Hslotread" with "[$Hb $Hslot]"). iIntros "[Hb Hslot]". wp_bind.
    destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      wp_bind. iApply (wp_if_int _ _ _ _ _ 0); first done.
      match goal with |- context [IfE _ (Call ?f ?args) _ _] =>
        set invocation := Call f args end.
      wp_bind. subst invocation. iApply wp_call_bind.
      iApply ("Hslotread" with "[$Hb $Hslot]"). iIntros "[Hb Hslot]". simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof ("Hnext" with "[$Hobj $Hflags $Hslot]") as "Hcallback".
      iApply (wp_wand with "Hcallback"). iIntros (v) "H".
      iDestruct "H" as (n Hn) "Hanswer".
      iApply (wp_if_int _ _ _ _ _ _ Hn).
      destruct (bool_decide (n ≠ 0)); iApply @wp_value.
      + iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. iApply wps_return.
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        iExists true. by iFrame.
      + iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. iApply wps_return.
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        iExists false. by iFrame.
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      wp_bind. iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iExists true. iSplit; first done. by iApply ("Hnext" with "[$Hobj $Hflags $Hslot]").
  Qed.

  Lemma wp_PyObject_IS_GC e api p R :
    fntbl_entry api (impl_PyObject_IS_GC (participation e)) -∗
    participation_entries e -∗ gc_probe p R -∗
    WP call_ptr api p {{ inquiry_post R }}.
  Proof.
    iIntros "#Hfn #Henv Hprobe".
    iApply (wp_pointer_blocks "obj" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto.
    { by rewrite /pointer_blocks lookup_fmap /=. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_gc_participation with "Henv Hprobe") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "HR". iApply wps_return. iFrame "HR". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma gc_probe_mono p P Q :
    gc_probe p P -∗ (∀ b, P b -∗ Q b) -∗ gc_probe p Q.
  Proof.
    iIntros "Hprobe Hnext". iDestruct "Hprobe" as (t flags target) "[Hview Hclose]".
    iExists t, flags, target. iFrame. iIntros "Hview".
    iSpecialize ("Hclose" with "Hview"). rewrite /inquiry_action.
    destruct (have_gc flags); last by iApply "Hnext".
    destruct target; last by iApply "Hnext".
    iApply (wp_wand with "Hclose"). iIntros (v) "H".
    iDestruct "H" as (n Hn) "HR". iExists n. iSplit; first done. by iApply "Hnext".
  Qed.

  Lemma gc_probe_static p t flags :
    inquiry_view p t flags None -∗
    gc_probe p (λ b, ⌜b = have_gc flags⌝ ∗ inquiry_view p t flags None)%I.
  Proof.
    iIntros "Hview". iExists t, flags, None. iFrame.
    iIntros "Hview". rewrite /inquiry_action. destruct (have_gc flags); by iFrame.
  Qed.
End Inquiry.
