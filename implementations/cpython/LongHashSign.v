From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import HashInteger.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps IndexBounds LongValue LongHashCode
  LongHashBits LongHashFrame LongHashValue LongHashOps LongHashFinish.

Local Open Scope string_scope.

Definition lh_word_input (narrow : bool) := if narrow then i32 else i64.

(* Only the sign starts as an int. The word view accepts a full-width
   signed argument, so a lossless widening comes first on that path. *)
Definition lh_as_word env casts narrow (e : expr) :=
  match casts with
  | NumericCasts => UnOp (CastOp (IntOp u64)) (IntOp (lh_word_input narrow)) e
  | WordViews => Call (Val (lh_word env))
      [if narrow then UnOp (CastOp (IntOp i64)) (IntOp i32) e else e]
  end.

Section Sign.
  Context `{!refinedcG Σ}.

  Lemma wp_lh_as_word env casts narrow e n (Φ : val -> iProp Σ) :
    signed_word_supported casts n -> n ∈ i64 ->
    lh_views env casts -∗
    WP e {{ v, ⌜val_to_Z v (lh_word_input narrow) = Some n⌝ ∗
      (∀ u, ⌜val_to_Z u u64 = Some (as_size_t n)⌝ -∗ Φ u) }} -∗
    WP lh_as_word env casts narrow e {{ Φ }}.
  Proof.
    iIntros (Hpos Hn) "Hviews He".
    destruct casts.
    - rewrite /lh_as_word. iApply wp_operand. iApply (wp_wand with "He").
      iIntros (v) "[%Hv Hnext]". change (0 <= n) in Hpos.
      change (-(2^63) <= n <= 2^63 - 1) in Hn.
      iApply (wp_integer_cast _ _ n); [done| |].
      { change (0 <= n <= 2^64 - 1). lia. }
      iIntros (u Hu). iApply "Hnext". iPureIntro.
      rewrite /as_size_t Z.mod_small; [done|change (0 <= n < 2^64); lia].
    - iDestruct "Hviews" as "[_ #Hword]". rewrite /lh_as_word.
      iApply wp_call_bind. iApply @wp_value. simpl.
      destruct narrow.
      + iApply wp_operand. iApply (wp_wand with "He"). iIntros (v) "[%Hv Hnext]".
        iApply (wp_integer_cast _ _ n); [done|done|]. iIntros (u Hu).
        iApply (wp_snakeeyes_word _ _ _ _ Hu with "Hword"). iApply "Hnext".
      + iApply (wp_wand with "He"). iIntros (v) "[%Hv Hnext]".
        iApply (wp_snakeeyes_word _ _ _ _ Hv with "Hword"). iApply "Hnext".
  Qed.

  Lemma wps_lh_product env casts f sv s xv x (Φ : val -> iProp Σ) :
    lh_layout f -> signed_word_supported casts s ->
    nonzero_sign s -> 0 <= x < hash_modulus ->
    val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    lh_views env casts -∗ lh_s f ↦ sv -∗ lh_x f ↦ xv -∗
    (∀ r, ⌜val_to_Z r i64 = Some (reserve_error (x * s))⌝ -∗
      lh_s f ↦|it_layout i32| -∗ lh_x f ↦|it_layout u64| -∗ Φ r) -∗
    WPs Goto "#4" {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros (Hl Hpos Hsign Hrange Hsv Hxv) "#Hviews Hs Hx Hnext".
    pose proof Hl as (_ & _ & Hx & Hs).
    have Hs64 : s ∈ i64.
    { change (-(2^63) <= s <= 2^63 - 1). destruct Hsign; lia. }
    have Hprod : (x * s)%Z ∈ i64.
    { change (-(2^63) <= x * s <= 2^63 - 1). rewrite /hash_modulus in Hrange.
      destruct Hsign as [->| ->]; lia. }
    have Hsupport : signed_word_supported casts (x * s).
    { destruct casts; last done. change (0 <= s) in Hpos.
      exact (Z.mul_nonneg_nonneg _ _ (proj1 Hrange) Hpos). }
    iApply (wps_goto _ _ _ (Val (lh_x f) <-{IntOp u64}
      (use{IntOp u64} (Val (lh_x f))) ×{IntOp u64, IntOp u64}
        (lh_as_word env casts true (use{IntOp i32} (Val (lh_s f))));
      lh_guard f false)%E); first by destruct casts.
    iNext. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply (wp_lh_as_word _ _ _ _ _ _ Hpos Hs64 with "Hviews").
    iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
    iSplit; first done. iIntros (u Hu).
    iApply (wp_hash_product _ _ _ _ _ Hxv Hu). iIntros (v Hv).
    iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iApply (wps_hash_reserve _ _ _ _ _ _ _ Hl Hsupport Hprod Hv with "Hviews Hx").
    iIntros (r Hr) "Hx". by iApply ("Hnext" with "[] Hs Hx").
  Qed.
End Sign.
