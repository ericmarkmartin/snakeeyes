From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare UnicodeNativeBytes
  UnicodeClass UnicodeJoinText UnicodeSliceSpan.

Local Open Scope Z_scope.

Section Bytes.
  Context `{!refinedcG Σ}.

  Lemma wp_compare_units api a b α β c d s t n :
    uj_fits c s -> uj_fits d t -> class_kind c = class_kind d -> length s = length t ->
    val_to_Z n u64 = Some (class_kind d * character_count t) ->
    mem_compare api -∗
    a ↦{α} uj_units c s -∗ b ↦{β} uj_units d t -∗
    WP mem_compare_call api a b n {{ v, a ↦{α} uj_units c s ∗ b ↦{β} uj_units d t ∗
      ∃ z, ⌜val_to_Z v i32 = Some z ∧ bool_to_Z (bool_decide (0 = z)) = same_text s t⌝ }}.
  Proof.
    iIntros (Hs Ht Hk Hlen Hn) "#Hlib Ha Hb".
    have [xs Hx] := native_serialized _ _ (uj_representable _ _ Hs).
    have [ys Hy] := native_serialized _ _ (uj_representable _ _ Ht).
    have Hxs := ul_byte_count c s. have Hys := ul_byte_count d t.
    rewrite /uj_units Hx /scan_bytes length_fmap Hk /character_count Hlen in Hxs.
    rewrite /uj_units Hy /scan_bytes length_fmap /character_count in Hys.
    have Hbytes : length xs = length ys by lia.
    iEval (rewrite /uj_units Hx) in "Ha". iEval (rewrite /uj_units Hy) in "Hb".
    iApply (wp_wand with "(Hlib [] [] Ha Hb)"); [done|by rewrite Hxs|].
    iIntros (v) "(Ha & Hb & %z & %Hz)". destruct Hz as [Hv Hsign].
    rewrite /uj_units Hx Hy. iFrame. iExists z. iPureIntro. split; first done.
    exact (native_equality _ _ _ _ _ _ _ Hs Ht Hk Hlen Hx Hy Hsign).
  Qed.
End Bytes.
