From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCObserveCode GCObserveBits GCParticipation.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition observation_body field test e :=
  match field with
  | IsTracked => impl_PyObject_GC_IsTracked test (participation e)
  | IsFinalized => impl_PyObject_GC_IsFinalized test (participation e)
  end.

Definition observed_object field (a : loc) :=
  let obj := (use{PtrOp} (Val a))%E in
  if field is IsTracked then UnOp (CastOp PtrOp) PtrOp obj else obj.

Definition observation_entry field test e (a : loc) :=
  (if{IntOp i32, Some "#1"}:
    (Call (Val (participation e)) [@{expr} use{PtrOp} (Val a)]) &&{IntOp i32, IntOp i32, i32}
      (Call (Val test) [observed_object field a])
     then Goto "#2" else Goto "#3")%E.

Lemma observation_code field test e a :
  let blocks := pointer_blocks (observation_body field test e) "obj" a in
  blocks !! "#0" = Some (observation_entry field test e a) /\
  blocks !! "#1" = Some (Return (i2v 0 i32))%E /\
  blocks !! "#2" = Some (Return (i2v 1 i32))%E /\
  blocks !! "#3" = Some (Goto "#1")%E.
Proof. by destruct field. Qed.

Section Observation.
  Context `{!refinedcG Σ}.

  Definition observation_entries field api e test as_gc :=
    (fntbl_entry api (observation_body field test e) ∗ participation_entries e ∗
     fntbl_entry test (bit_body field as_gc) ∗ fntbl_entry as_gc impl__Py_AS_GC)%I.

  Definition after_inquiry field p (R : bool -> iProp Σ) (participates : bool) :=
    if participates then
      (∃ k, bit_cell field p k ∗ (bit_cell field p k -∗ R (bit_value field k)))%I
    else R false.

  Lemma wp_observed_call test field a p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    (a ↦ val_of_loc p -∗ WP call_ptr test p {{ Φ }}) -∗
    WP Call (Val test) [observed_object field a] {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcall". iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Ha) as "#Hread".
    destruct field; last by iApply ("Hread" with "Ha Hcall").
    iPoseProof (read_cast with "Hread") as "#Hcast".
    by iApply ("Hcast" with "Ha Hcall").
  Qed.

  (* If participation is false there is no GC header access. Otherwise
     the cell is opened in the state produced by the inquiry. *)
  Lemma wp_gc_observe field api e test as_gc p R :
    observation_entries field api e test as_gc -∗
    gc_probe p (after_inquiry field p R) -∗
    WP call_ptr api p {{ inquiry_post R }}.
  Proof.
    iIntros "(Hfn & Henv & Htest & Hhead) Hprobe".
    iApply (wp_pointer_blocks "obj" with "Hfn"); [by destruct field|by destruct field|by destruct field|].
    iIntros (a Ha) "Ha".
    destruct (observation_code field test e a) as (H0 & H1 & H2 & H3).
    iApply wps_goto; first exact H0. iNext. rewrite /observation_entry.
    wps_bind. rewrite /LogicalAnd.
    set invoke := (Call (Val (participation e)) [@{expr} use{PtrOp} (Val a)])%E.
    wp_bind. subst invoke.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_gc_participation with "Henv Hprobe") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (b Hv) "Hafter". iApply (wp_if_int _ _ _ _ _ _ Hv).
    destruct b.
    - rewrite bool_decide_true; last done.
      iDestruct "Hafter" as (k) "[Hcell Hclose]".
      set invoke := Call (Val test) [observed_object field a]. wp_bind. subst invoke.
      iApply (wp_observed_call _ _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp_gc_bit with "Htest Hhead Hcell") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hcell]".
      iSpecialize ("Hclose" with "Hcell"). iApply (wp_if_int _ _ _ _ _ _ Hr).
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      destruct (bit_value field k); iApply @wp_value.
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        iApply wps_goto; first exact H2. iNext. iApply wps_return.
        iFrame "Ha". iExists true. by iFrame.
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        iApply wps_goto; first exact H3. iNext. iApply wps_goto; first exact H1. iNext.
        iApply wps_return. iFrame "Ha". iExists false. by iFrame.
    - iApply @wp_value. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first exact H3. iNext. iApply wps_goto; first exact H1. iNext.
      iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iExists false. iSplit; first done. done.
  Qed.
End Observation.
