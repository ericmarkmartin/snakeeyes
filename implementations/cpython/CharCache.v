From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import UnicodeCharCode CharFrame CharAddress TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Opaque struct_runtime struct_statics struct_singletons struct__Py_global_strings
  struct_ascii_record struct_latin1_record.

Section Cache.
  Context `{!refinedcG Σ}.

  (* CPython has two arrays, selected after promoting ch to int.
     The low array is indexed by the original unsigned char. *)
  Theorem wp_get_latin1_char api rt v n :
    val_to_Z v u8 = Some n ->
    fntbl_entry api (impl_get_latin1_char rt) -∗ loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [Val v] {{ r, ⌜r = val_of_loc (char_cache rt n)⌝ }}.
  Proof.
    iIntros (Hv) "Hfn #Hrt".
    have Hrange := val_to_Z_in_range _ _ _ Hv. change (0 ≤ n ≤ 255) in Hrange.
    have Hpromote : n ∈ i32 by change (-2147483648 ≤ n ≤ 2147483647); lia.
    iApply (wp_scalar_local u8 "ch" "o" with "Hfn"); [done|done|done|exact Hv|]. iIntros (a m Ha) "Ha Hm".
    iApply wps_goto; first reflexivity. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_integer_cast _ _ _ _ _ Hv Hpromote). iIntros (u Hu). wp_bind.
    iApply (wp_int_lt _ _ _ n 128); [done|done|]. iNext.
    rewrite /char_cache. destruct (decide (n < 128)).
    - rewrite bool_decide_true; last done.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply wp_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_char_slot _ false _ _ _ _ Hv ltac:(lia) with "Hrt").
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". by iApply (wps_return_local_pointer with "Ha Hm").
    - rewrite bool_decide_false; last done.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iApply wp_operand. iApply wp_left_operand.
      iApply wp_left_operand. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_integer_cast _ _ _ _ _ Hv Hpromote). iIntros (w Hw).
      iApply (wp_int_arithop _ _ _ _ n 128 (n - 128)); [done|done|done| |].
      { change (-2147483648 ≤ n - 128 ≤ 2147483647). lia. }
      iIntros (idx Hidx). iNext.
      iApply (wp_char_slot _ true _ _ _ _ (val_to_of_Z _ _ _ _ Hidx) ltac:(lia) with "Hrt").
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". by iApply (wps_return_local_pointer with "Ha Hm").
  Qed.
End Cache.
