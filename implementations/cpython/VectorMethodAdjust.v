From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorArguments.
From SnakeEyes.CAPI Require Import Stack Branch VectorCount VectorCall.
From SnakeEyes.CPython Require Import VectorCount VectorDispatchFrame VectorExport
  VectorMethodFrame VectorMethodArgs.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Adjust.
  Context `{!refinedcG Σ}.
  Variable env : VectorFields.vector_symbols.
  Variable dec get : loc.

  Lemma wps_vm_adjust f p fr raw flag unbound Φ :
    vm_layout f -> val_to_Z (nargsf fr) u64 = Some raw -> 0 < raw ->
    val_to_Z flag i32 = Some (bool_to_Z unbound) ->
    loc_in_bounds (values_pointer fr offset{void*}ₗ 1) 0 -∗
    vm_args f p fr -∗ vm_flag f ↦ flag -∗
    (∀ v, ⌜val_to_Z v u64 = Some (vm_adjust unbound raw)⌝ -∗
      vm_args f p (vm_forward fr unbound v) -∗ vm_flag f ↦|it_layout i32| -∗
      WPs Goto "#2" {{ vm_blocks env dec get f, Φ }}) -∗
    WPs Goto "#6" {{ vm_blocks env dec get f, Φ }}.
  Proof.
    iIntros (((_ & Ha & Hn & _) & _ & _ & _ & Hu) Hv Hpos Hflag)
      "#Hbounds (Hp & Ha & Hn & Hk) Hu Hnext".
    va_jump. va_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hu Hflag with "Hu"). iIntros "Hu".
    iPoseProof (forget_int _ _ _ _ Hu Hflag with "Hu") as "Hu".
    iApply (wps_if _ _ _ _ _ _ _ _ Hflag). destruct unbound.
    - va_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
      iApply wp_right_operand. iApply wp_count_mask.
      iApply (wp_int_arithop _ _ _ _ raw (Z.ones 63) (nargs raw)); [done|done|done|done|].
      iIntros (v Hraw). iNext. have Hout := val_to_of_Z _ _ _ _ Hraw.
      iApply (wps_store _ _ _ (IntOp u64) with "Hn"); first exact (val_to_Z_length _ _ _ Hout).
      iIntros (_) "Hn". by iApply ("Hnext" with "[] [$Hp $Ha $Hn $Hk] Hu").
    - va_jump. wps_bind. iApply wp_right_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_ptr_offset _ _ _ _ _ 1 with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (_) "Ha". wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
      iApply (wp_int_arithop _ _ _ _ raw 1 (raw - 1)); [done|done|done| |].
      { have Hrange := val_to_Z_in_range _ _ _ Hv.
        change (0 ≤ raw ≤ 18446744073709551615) in Hrange.
        change (0 ≤ raw - 1 ≤ 18446744073709551615). lia. }
      iIntros (v Hraw). iNext. have Hout := val_to_of_Z _ _ _ _ Hraw.
      iApply (wps_store _ _ _ (IntOp u64) with "Hn"); first exact (val_to_Z_length _ _ _ Hout).
      iIntros (_) "Hn". by iApply ("Hnext" with "[] [$Hp $Ha $Hn $Hk] Hu").
  Qed.
End Adjust.
