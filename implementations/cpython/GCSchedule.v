From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import TruthOps GCScheduleCode GCBreaker.

Local Open Scope string_scope.

Record breaker_env := BreakerEnv {
  test_bit : loc;
  set_bit : loc;
  read_bits : loc;
  atomic_or : loc;
}.

Definition gc_bit :=
  UnOp (CastOp (IntOp u64)) (IntOp u32)
    (BinOp ShlOp (IntOp u32) (IntOp u32) (Val (i2v 1 u32))
      (UnOp (CastOp (IntOp u32)) (IntOp i32) (Val (i2v 4 i32)))).

Section Schedule.
  Context `{!refinedcG Σ}.

  Definition breaker_entries b api : iProp Σ :=
    (fntbl_entry api (impl__Py_ScheduleGC (test_bit b) (set_bit b)) ∗
     fntbl_entry (test_bit b) (impl__Py_eval_breaker_bit_is_set (read_bits b)) ∗
     fntbl_entry (set_bit b) (impl__Py_set_eval_breaker_bit (atomic_or b)))%I.

  Definition after_read b t (P : iProp Σ) bits : iProp Σ :=
    if has_bit bits 16 then P else
      (∀ bit, ⌜val_to_Z bit u64 = Some 16⌝ -∗
       WP Call (Val (atomic_or b)) [Val (eval_breaker t);Val bit] {{ _, P }})%I.

  Definition breaker_service b t (P : iProp Σ) : iProp Σ :=
    (WP call_ptr (read_bits b) (eval_breaker t) {{ breaker_read (after_read b t P) }})%I.

  Lemma wp_gc_bit (Φ : val -> iProp Σ) :
    (∀ bit, ⌜val_to_Z bit u64 = Some 16⌝ -∗ Φ bit) -∗ WP gc_bit {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /gc_bit. iApply wp_operand. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 4 u32) 4); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 1 4 16); [done|done|done|done|].
    iIntros (v Hv). iNext. iApply (wp_integer_cast _ _ 16); [by eapply val_to_of_Z|done|done].
  Qed.

  Local Ltac schedule_jump :=
    iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  (* The relaxed load determines whether the sequentially consistent
     OR is required. No assumption about interference is needed here. *)
  Theorem wp__Py_ScheduleGC b api t P :
    breaker_entries b api -∗ loc_in_bounds t (ly_size struct__ts) -∗ breaker_service b t P -∗
    WP call_ptr api t {{ _, P }}.
  Proof.
    iIntros "(Hapi & Htest & Hset) #Ht Hread".
    iApply (wp_pointer_blocks "tstate" with "Hapi"); [done|done|done|].
    iIntros (a Ha) "Ha". schedule_jump. wps_bind.
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_gc_bit. iIntros (bit Hbit).
    iPoseProof (wp__Py_eval_breaker_bit_is_set _ _ _ _ _ _ Hbit
      with "Htest Ht Hread") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (bits Hr) "Hafter".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (has_bit bits 16))); [done|done|]. iNext.
    iEval (rewrite /after_read) in "Hafter". destruct (has_bit bits 16).
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. schedule_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. schedule_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wp_gc_bit. iIntros (u Hu).
      iPoseProof ("Hafter" $! u with "[]") as "Hor"; first done.
      iPoseProof (wp__Py_set_eval_breaker_bit _ _ _ _ _ _ Hu with "Hset Ht Hor") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "HP".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Schedule.

Lemma gc_bit_already_set bits :
  has_bit bits 16 = true -> Z.lor bits 16 = bits.
Proof.
  rewrite /has_bit bool_decide_eq_true. change 16 with (2^4)%Z. intros Hset.
  have Hbit : Z.testbit bits 4 = true.
  { destruct (Z.testbit bits 4) eqn:Hbit; first done.
    exfalso. apply Hset. apply Z.bits_inj. intros i. rewrite Z.land_spec Z.bits_0.
    destruct (decide (4 = i)) as [<-|Hne]; first by rewrite Hbit.
    by rewrite Z.pow2_bits_false // andb_false_r. }
  apply Z.bits_inj. intros i. rewrite Z.lor_spec.
  destruct (decide (4 = i)) as [<-|Hne]; first by rewrite Hbit.
  by rewrite Z.pow2_bits_false // orb_false_r.
Qed.

Section Exclusive.
  Context `{!refinedcG Σ}.

  (* A specialization for a thread with exclusive access to the
     breaker. The two atomic contracts are the only memory operations
     needed for this specialization. *)
  Definition breaker_access b t (word : Z -> iProp Σ) : iProp Σ :=
    ((□ ∀ bits, word bits -∗
       WP call_ptr (read_bits b) (eval_breaker t) {{ v, ⌜val_to_Z v u64 = Some bits⌝ ∗ word bits }}) ∗
     (□ ∀ bits bit mask, ⌜val_to_Z bit u64 = Some mask⌝ -∗ word bits -∗
       WP Call (Val (atomic_or b)) [Val (eval_breaker t);Val bit]
         {{ v, ⌜val_to_Z v u64 = Some bits⌝ ∗ word (Z.lor bits mask) }}))%I.

  Lemma breaker_exclusive b t word bits :
    breaker_access b t word -∗ word bits -∗ breaker_service b t (word (Z.lor bits 16)).
  Proof.
    iIntros "[#Hload #Hor] Hword". iPoseProof ("Hload" with "Hword") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hword]".
    iExists bits. iSplit; first done. rewrite /after_read.
    destruct (has_bit bits 16) eqn:Hset; first by rewrite (gc_bit_already_set _ Hset).
    iIntros (u Hu). iPoseProof ("Hor" $! bits u 16 with "[] Hword") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). by iIntros (old) "[_ $]".
  Qed.

  Corollary wp_schedule_exclusive b api t word bits :
    breaker_entries b api -∗ loc_in_bounds t (ly_size struct__ts) -∗
    breaker_access b t word -∗ word bits -∗
    WP call_ptr api t {{ _, word (Z.lor bits 16) }}.
  Proof.
    iIntros "Hentries Hbound Haccess Hword".
    iApply (wp__Py_ScheduleGC with "Hentries Hbound").
    by iApply (breaker_exclusive with "Haccess Hword").
  Qed.
End Exclusive.
