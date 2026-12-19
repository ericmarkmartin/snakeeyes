From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare UnicodeClass UnicodeUnit
  UnicodeJoinSource UnicodeJoinText UnicodeOrder UnicodeCompareWords.

Local Open Scope Z_scope.

Definition uca_prefix s t :=
  compare_text (take (uo_common s t) s) (take (uo_common s t) t).

Section Prefix.
  Context `{!refinedcG Σ}.

  Lemma uca_prefix_loan p α bytes k :
    p ↦{α} scan_bytes bytes -∗ p ↦{α} scan_bytes (take k bytes) ∗
      (p ↦{α} scan_bytes (take k bytes) -∗ p ↦{α} scan_bytes bytes).
  Proof.
    iIntros "Hbytes".
    have Hsplit : scan_bytes bytes = scan_bytes (take k bytes) ++ scan_bytes (drop k bytes).
    { by rewrite /scan_bytes -fmap_app take_drop. }
    rewrite Hsplit !heap_mapsto_app.
    iDestruct "Hbytes" as "[$ Htail]". iIntros "$". done.
  Qed.

  Lemma uca_terminated_loan q β bs k :
    q ↦{β} terminated bs -∗ q ↦{β} scan_bytes (take k bs) ∗
      (q ↦{β} scan_bytes (take k bs) -∗ q ↦{β} terminated bs).
  Proof.
    rewrite /terminated fmap_app heap_mapsto_app. iIntros "[Hbytes Hend]".
    iDestruct (uca_prefix_loan _ _ _ k with "Hbytes") as "[$ Hclose]".
    iIntros "Hbytes". iFrame "Hend". by iApply "Hclose".
  Qed.

  (* Compare only the common number of bytes. The right-hand NUL
     terminator and both unused suffixes are never given to memcmp. *)
  Lemma wp_uca_prefix api p x q β s bs nv :
    class_width (ui_class x) = ByteWidth -> uj_text x s ->
    val_to_Z nv u64 = Some (Z.min (character_count s) (Z.of_nat (length bs))) ->
    mem_compare api -∗ uj_source p x -∗ q ↦{β} terminated bs -∗
    WP mem_compare_call api (ui_payload p x) q nv {{ v,
      uj_source p x ∗ q ↦{β} terminated bs ∗
      ∃ z, ⌜val_to_Z v i32 = Some z ∧ Z.sgn z = uca_prefix s (byte_val <$> bs)⌝ }}.
  Proof.
    iIntros (Hwidth [_ [Hfit Hbytes]] Hn) "#Hcmp (%Hshape & Ha & Hb & Hc & Hdata) Hstr".
    have Hfits := uj_representable _ _ Hfit. rewrite Hwidth in Hfits.
    have [xs [Hs Hxs]] := uo_octets _ Hfits. rewrite /uj_units Hwidth Hxs in Hbytes.
    set k := uo_common s (byte_val <$> bs).
    have Hk : k = Nat.min (length xs) (length bs).
    { by rewrite /k /uo_common Hs !length_fmap. }
    have Hlen : length (take k xs) = length (take k bs) by rewrite !length_take Hk; lia.
    have Hv : val_to_Z nv u64 = Some (Z.of_nat (length (take k xs))).
    { rewrite Hn /character_count Hs length_fmap length_take Hk Nat2Z.inj_min Nat2Z.inj_min. f_equal. lia. }
    iEval (rewrite Hbytes) in "Hdata".
    iDestruct (uca_prefix_loan _ _ _ k with "Hdata") as "[Hl Hlback]".
    iDestruct (uca_terminated_loan _ _ _ k with "Hstr") as "[Hr Hrback]".
    iApply (wp_wand with "(Hcmp [] [] Hl Hr)"); [done|done|].
    iIntros (v) "(Hl & Hr & %z & %Hz)".
    iDestruct ("Hlback" with "Hl") as "Hdata". iDestruct ("Hrback" with "Hr") as "Hstr".
    iEval (rewrite -Hbytes) in "Hdata". iFrame "Ha Hb Hc Hdata Hstr".
    iSplit; first done. iExists z. iPureIntro.
    rewrite /uca_prefix -/k {1}Hs -!fmap_take. done.
  Qed.
End Prefix.
