From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe ProtocolCode SequenceCheck
  ReserveCells StackUnpackFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition su_bit (valid : bool) : Z := if valid then 1 ≪ 28 else 0.

(* A non-string key clears the accumulator. Subsequent string keys
   still get processed, but cannot turn the bit back on. *)
Lemma su_intersect flags valid :
  Z.land (su_bit valid) flags = su_bit (valid && feature flags (1 ≪ 28)).
Proof.
  destruct valid; last by rewrite /su_bit Z.land_0_l.
  have Hbit : Z.land flags (2^28) = if Z.testbit flags 28 then 2^28 else 0.
  { apply Z.bits_inj. intros i. rewrite Z.land_spec.
    destruct (decide (28 = i)) as [<-|Hne].
    - destruct (Z.testbit flags 28); first done. by rewrite Z.bits_0.
    - rewrite Z.pow2_bits_false // andb_false_r.
      destruct (Z.testbit flags 28); [by rewrite Z.pow2_bits_false|by rewrite Z.bits_0]. }
  change (Z.land (2^28) flags = su_bit (feature flags (2^28))).
  rewrite Z.land_comm /feature Hbit. by destruct (Z.testbit flags 28).
Qed.

Definition su_mask_expr e f :=
  ((use{IntOp u64} (Val (su_mask f))) &{IntOp u64, IntOp u64}
    (use{IntOp u64} ((receiver_type (su_type e) (su_key f)) at{struct__typeobject} "tp_flags")))%E.

Section Flags.
  Context `{!refinedcG Σ}.

  Definition su_checked f valid :=
    (∃ v, ⌜has_layout_loc (su_mask f) (it_layout u64) ∧ val_to_Z v u64 = Some (su_bit valid)⌝ ∗
      su_mask f ↦ v)%I.

  Definition su_key_flag p string_key :=
    (∃ t flags, ⌜feature flags (1 ≪ 28) = string_key⌝ ∗ object_type p t ∗ type_flags t flags)%I.

  Lemma wps_su_mask Q Φ e f p valid b s :
    fntbl_entry (su_type e) impl_Py_TYPE -∗ su_checked f valid -∗
    pointer_word (su_key f) p -∗ su_key_flag p b -∗
    (su_checked f (valid && b) -∗ pointer_word (su_key f) p -∗ su_key_flag p b -∗
      WPs s {{ Q, Φ }}) -∗
    WPs (Val (su_mask f) <-{IntOp u64} su_mask_expr e f; s) {{ Q, Φ }}.
  Proof.
    iIntros "#Htype Hmask [%Hp Hp] Hflag Hnext".
    iDestruct "Hmask" as (v [Ha Hv]) "Ha".
    iDestruct "Hflag" as (t flags <-) "[Hobj Hflags]".
    rewrite /su_mask_expr. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand.
    iPoseProof (read_receiver_type _ _ p t Hp with "Htype") as "#Hptr".
    iApply (read_int_field _ _ _ struct__typeobject "tp_flags" u64 flags _
      ltac:(by eexists) with "Hptr [$Hp $Hobj] Hflags").
    iIntros (u Hu) "[Hp Hobj] Hflags".
    iApply (wp_int_arithop _ _ _ _ (su_bit valid) flags (Z.land (su_bit valid) flags));
      [done|done|done|done|].
    iIntros (r Hr). iNext. rewrite su_intersect in Hr.
    have Hres := val_to_of_Z _ _ _ _ Hr.
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha".
    iApply (wps_store _ _ _ (IntOp u64) with "Ha"); first exact (val_to_Z_length _ _ _ Hres).
    iIntros (_) "Ha".
    iApply ("Hnext" with "[Ha] [$Hp] [Hobj Hflags]"); [|done|].
    - iExists r. by iFrame.
    - iExists t, flags. by iFrame.
  Qed.
End Flags.
