From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeAllocation CharFrame
  CharAddress CharCache CharData CharWrite TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition allocate_character e (v : val) :=
  Call (Val (ch_new e)) [Val (i2v 1 i64); Val v].

Section Character.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition character_route e v n Φ :=
    (if decide (n < 256) then
       ∀ octet, ⌜val_to_Z octet u8 = Some n⌝ -∗
         WP Call (Val (ch_cached e)) [Val octet] {{ Φ }}
     else WP allocate_character e v {{ unicode_space (Φ (val_of_loc NULL_loc))
       (λ p, fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind ∗
             character_space (ch_data e) p n (Φ (val_of_loc p))) }})%I.

  (* The generated adaptation keeps the uncached state.kind access at
     a separate named helper address. Only a successful allocation can
     reach that call. *)
  Theorem wp_unicode_char e api v n Φ :
    val_to_Z v u32 = Some n ->
    fntbl_entry api (character_body e) -∗ character_route e v n Φ -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hrun".
    iApply (wp_scalar_local u32 "ch" "unicode" with "Hfn"); [done|done|done|exact Hv|].
    iIntros (a m Ha) "Ha Hm". char_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 256 u32) 256); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 256); [done|done|]. iNext.
    rewrite /character_route. destruct (decide (n < 256)).
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. char_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_integer_cast _ _ _ _ _ Hv).
      { have Hlo : 0 ≤ n := proj1 (val_to_Z_in_range _ _ _ Hv).
        change (0 ≤ n ≤ 255). lia. }
      iIntros (x Hx). iApply (wp_wand with "(Hrun [//])"). iIntros (r) "HΦ".
      iApply wps_return. by iFrame.
    - rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. char_jump. char_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hrun"). iIntros (d) "Hspace".
      iApply (wps_unicode_space with "Hm Hspace"). iSplit.
      + iIntros "Hm HΦ". char_jump. iApply wps_return. by iFrame.
      + iIntros (p [_ Hm]) "Hm [Hkind Hcell]". char_jump.
        by iApply (wps_character_write _ _ _ _ _ _ _ Ha Hm Hv with "Ha Hm Hkind Hcell").
  Qed.

  Corollary wp_unicode_char_cached e api rt v n :
    val_to_Z v u32 = Some n -> n < 256 ->
    fntbl_entry api (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [Val v] {{ r, ⌜r = val_of_loc (char_cache rt n)⌝ }}.
  Proof.
    iIntros (Hv Hcached) "Hfn Hget Hrt".
    iApply (wp_unicode_char _ _ _ _ _ Hv with "Hfn").
    rewrite /character_route decide_True; last done. iIntros (b Hb).
    by iApply (wp_get_latin1_char _ _ _ _ Hb with "Hget Hrt").
  Qed.
End Character.
