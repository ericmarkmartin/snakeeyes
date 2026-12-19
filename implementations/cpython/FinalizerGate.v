From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck GCLinks GCType
  GCPreHeader GCObserveBits GCParticipation FinalizerCode FinalizerMark.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record finalize_env := FinalizeEnv {
  fz_type : loc;
  fz_gc : loc;
  fz_head : loc;
  fz_finalized : loc;
  fz_mark : loc
}.

Definition finalize_body e :=
  impl_PyObject_CallFinalizer (fz_type e) (fz_finalized e) (fz_mark e) (fz_gc e).

Definition skip_finalizer flags k := have_gc flags && bit_value IsFinalized k.

Definition finalized_test e (a b : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (Call (Val (fz_gc e)) [(use{PtrOp} (Val b))%E; feature_bit_expr 14])
    (Call (Val (fz_finalized e)) [(use{PtrOp} (Val a))%E]).

Lemma finalize_layout :
  ly_size struct__typeobject = 416%nat /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat /\
  offset_of (sl_members struct__typeobject) "tp_finalize" = Some 392%nat.
Proof. done. Qed.

Section Gate.
  Context `{!refinedcG Σ}.

  (* GCNewCode uses the same inline _PyType_HasFeature from object.c
     with the tp_flags layout checked in that projection. *)
  Definition finalize_entries api e :=
    (fntbl_entry api (finalize_body e) ∗ fntbl_entry (fz_type e) impl_Py_TYPE ∗
      fntbl_entry (fz_gc e) GCNewCode.impl__PyType_HasFeature ∗
      fntbl_entry (fz_head e) impl__Py_AS_GC ∗
      fntbl_entry (fz_finalized e) (impl__PyGC_FINALIZED (fz_head e)) ∗
      fntbl_entry (fz_mark e) (impl__PyGC_SET_FINALIZED (fz_head e)))%I.

  Definition finalizer_flags p t flags k :=
    (collector_flags t flags ∗ if have_gc flags then bit_cell IsFinalized p k else emp)%I.

  Lemma read_finalized_test e a b p t flags k :
    has_layout_loc a void* -> has_layout_loc b void* ->
    fntbl_entry (fz_gc e) GCNewCode.impl__PyType_HasFeature -∗
    fntbl_entry (fz_head e) impl__Py_AS_GC -∗
    fntbl_entry (fz_finalized e) (impl__PyGC_FINALIZED (fz_head e)) -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ val_of_loc t ∗ finalizer_flags p t flags k)
      (finalized_test e a b) (skip_finalizer flags k).
  Proof.
    iIntros (Ha Hb) "#Htest #Hhead #Hbit".
    iApply (flag_and with "[] []").
    - iIntros "!>" (Φ) "(Ha & Hb & Hflags & Hlink) HΦ".
      iApply (wp_gc_test _ _ _ _ _ 16384 _ Hb with "Htest Hb Hflags []"); first iApply wp_gc_mask.
      iIntros (v Hv) "Hb Hflags". by iApply ("HΦ" with "[] [$Ha $Hb $Hflags $Hlink]").
    - iIntros "!>" (Hgc). rewrite /finalizer_flags Hgc.
      iIntros "!>" (Φ) "(Ha & Hb & Hflags & Hlink) HΦ".
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp_gc_bit IsFinalized _ _ _ _ with "Hbit Hhead Hlink") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hlink]".
      iApply ("HΦ" with "[] [$Ha $Hb $Hflags $Hlink]"). by destruct (bit_value IsFinalized k).
  Qed.

  (* The slot can change the flags and GC-list links. Only the cached
     type's flags and, if needed, the receiver's current previous-link
     word are required on return. *)
  Definition finalizer_return p t (Q : iProp Σ) :=
    (∃ flags k, finalizer_flags p t flags k ∗
      (finalizer_flags p t flags (marked_link k) -∗ Q))%I.
End Gate.
