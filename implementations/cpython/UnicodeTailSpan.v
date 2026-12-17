From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UCS4Input UnicodeUnit UnicodeClass UnicodeJoinSource
  UnicodeJoinText UnicodeSliceSpan UnicodeTailRoute UnicodeTailPoints UnicodeTailFrame
  UnicodeTailCompare MemCompare UnicodeCompareBytes.

Local Open Scope Z_scope.

Section Span.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition ut_borrow p q x y P :=
    (□ (P -∗ ∃ α β,
      ui_payload p x ↦{α} ui_bytes x ∗ ui_payload q y ↦{β} ui_bytes y ∗
      (ui_payload p x ↦{α} ui_bytes x -∗ ui_payload q y ↦{β} ui_bytes y -∗ P)))%I.

  Lemma ut_span_open p x s α t off :
    uj_text x s -> ut_window s t off ->
    ui_payload p x ↦{α} ui_bytes x -∗
    ul_start p x off ↦{α} uj_units (ui_class x) (ut_slice s t off) ∗
    (ul_start p x off ↦{α} uj_units (ui_class x) (ut_slice s t off) -∗
      ui_payload p x ↦{α} ui_bytes x).
  Proof.
    intros [_ [_ Hraw]] Hwin.
    set left := take (Z.to_nat off) s.
    set right := drop (length t) (drop (Z.to_nat off) s).
    have Hsplit : s = left ++ (ut_slice s t off ++ right).
    { by rewrite /left /right ut_slice_window // !take_drop. }
    have Hlen : Z.of_nat (length left) = off.
    { rewrite /left length_take. rewrite /ut_window /character_count in Hwin. lia. }
    rewrite Hraw {1 4}Hsplit /uj_units !native_split /source_at !unit_offset Hlen.
    iIntros "(Hl & Hmid & Hr)". iFrame "Hmid". iIntros "Hmid". by iFrame.
  Qed.

  (* The compare service receives a loan of precisely the requested
     window, excluding both terminators. The address must already
     be valid when C computes the first argument to memcmp. *)
  Lemma ut_comparable_from e p q x y s t P :
    uj_text x s -> uj_text y t ->
    mem_compare (ut_compare e) -∗ ut_borrow p q x y P -∗ ut_comparable e p q x y s t P.
  Proof.
    iIntros (Hx Hy) "#Hcmp #Hborrow". iIntros (off Hwin _ Hsame) "HP".
    iDestruct ("Hborrow" with "HP") as (α β) "(Hl & Hr & Hback)".
    iDestruct (ut_span_open _ _ _ _ _ _ Hx Hwin with "Hl") as "[Hmid Hclose]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hmid") as "#Hb".
    iSplitL "Hmid Hr Hclose Hback"; first by iApply ("Hback" with "(Hclose Hmid) Hr").
    iFrame "Hb". iIntros (n Hn) "HP".
    iDestruct ("Hborrow" with "HP") as (γ δ) "(Hl & Hr & Hback)".
    iDestruct (ut_span_open _ _ _ _ _ _ Hx Hwin with "Hl") as "[Hmid Hclose]".
    destruct Hx as [_ [Hs _]]. destruct Hy as [_ [Ht Hy]].
    have Hfits : uj_fits (ui_class x) (ut_slice s t off).
    { rewrite ut_slice_window //. by apply Forall_take, Forall_drop. }
    iEval (rewrite Hy) in "Hr".
    iPoseProof (wp_compare_units _ _ _ _ _ _ _ _ _ _ Hfits Ht Hsame
      (ut_slice_length _ _ _ Hwin) Hn with "Hcmp Hmid Hr") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hmid & Hr & $)".
    iApply ("Hback" with "(Hclose Hmid) [Hr]"). by rewrite Hy.
  Qed.
End Span.
