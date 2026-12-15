From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Stack Branch ObjectInit.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck GCNewCode GCType GCPreHeader
  GenericCode GenericBounds GenericSize GenericWorker.

Local Open Scope string_scope.

Definition inline_expr (a : loc) :=
  BinOp AndOp (IntOp u64) (IntOp u64)
    (use{IntOp u64} ((!{PtrOp} (Val a)) at{struct__typeobject} "tp_flags"))%E inline_bit.

Section Dimensions.
  Context `{!refinedcG Σ}.

  Lemma wp_inline_read a h flags (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> feature flags 4 = false ->
    a ↦ val_of_loc h -∗ collector_flags h flags -∗
    (∀ r, ⌜val_to_Z r u64 = Some 0⌝ -∗ a ↦ val_of_loc h -∗ collector_flags h flags -∗ Φ r) -∗
    WP inline_expr a {{ Φ }}.
  Proof.
    iIntros (Ha Hinline) "Ha Hflags Hnext".
    rewrite /feature bool_decide_eq_false in Hinline.
    have Hzero : Z.land flags 4 = 0 by lia.
    rewrite /inline_expr. iApply wp_left_operand.
    iPoseProof (read_local _ h Ha) as "#Hread".
    iApply (read_int_field _ _ _ struct__typeobject "tp_flags" u64 flags _
      ltac:(by eexists) with "Hread Ha Hflags"). iIntros (v Hv) "Ha Hflags".
    iApply wp_right_operand. iApply (wp_wand with "[]"); first iApply wp_inline_mask.
    iIntros (u) "%Hu". iApply (wp_int_arithop _ _ _ _ flags 4 (Z.land flags 4));
      [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Ha Hflags").
    iPureIntro. rewrite -Hzero. by eapply val_to_of_Z.
  Qed.

  Definition dimension_entries d : iProp Σ :=
    (fntbl_entry (generic_size d) impl__PyObject_VAR_SIZE ∗
     fntbl_entry (generic_prefix d) (impl__PyType_PreHeaderSize (generic_test d)) ∗
     fntbl_entry (generic_test d) impl__PyType_HasFeature)%I.

  Lemma wps_worker_dimensions d f h i n l flags Φ :
    val_to_Z i i64 = Some n -> generic_fits c_target l n -> feature flags 4 = false ->
    dimension_entries d -∗ instance_extent h l -∗ collector_flags h flags -∗
    worker_input f h i -∗ var_size f ↦|it_layout u64| -∗ var_prefix f ↦|it_layout u64| -∗
    (instance_extent h l -∗ collector_flags h flags -∗ worker_input f h i -∗
      worker_lengths f (body c_target l n) (preheader_size flags) -∗
      WPs Goto "#1" {{ worker_blocks d f, Φ }}) -∗
    WPs Goto "#0" {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros (Hi Hfit Hinline) "(Hsize & Hprefix & Htest) Hextent Hflags
      [%Hargs [Ha Hb]] Hs Hk Hnext".
    destruct Hargs as [Ha Hb]. pose proof (proj1 (variable_bounds _ _ Hfit)) as Hinc.
    worker_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 1); [done|done|]. iIntros (one Hone).
    iApply (wp_int_arithop _ _ _ _ n 1 (n+1)); [done|done|done|done|].
    iIntros (idx Hidx). iNext.
    iPoseProof (wp__PyObject_VAR_SIZE _ _ _ _ _ (val_to_of_Z _ _ _ _ Hidx) Hfit
      with "Hsize Hextent") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hextent]".
    iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (Hs) "Hs". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp__PyType_PreHeaderSize with "Hprefix Htest Hflags") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hflags]".
    iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hk) "Hk". wps_bind.
    iApply (wp_inline_read _ _ _ _ Ha Hinline with "Ha Hflags"). iIntros (u Hu) "Ha Hflags".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. worker_jump.
    iApply ("Hnext" with "Hextent Hflags [$Ha $Hb] [Hs Hk]"); first done.
    iExists r, v. by iFrame.
  Qed.
End Dimensions.
