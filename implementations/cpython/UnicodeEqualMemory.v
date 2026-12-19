From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeUnit UnicodeClass UnicodeJoinSource
  UnicodeJoinText UnicodeCompareWords MemCompare.

Local Open Scope Z_scope.

Lemma ue_byte_match z xs ys :
  Z.sgn z = byte_order xs ys ->
  bool_to_Z (bool_decide (z = 0)) = same_text (byte_val <$> xs) (byte_val <$> ys).
Proof.
  intros H. have Heq : z = 0 ↔ byte_val <$> xs = byte_val <$> ys.
  { by rewrite -(Z.sgn_null_iff z) H /byte_order cmp_equal. }
  rewrite /same_text. match goal with |- _ = (if ?d then _ else _) => destruct d end.
  - rewrite bool_decide_eq_true_2; [done|tauto].
  - rewrite bool_decide_eq_false_2; first done. tauto.
Qed.

Lemma ue_byte_count s t :
  character_count t ≠ character_count s -> same_text s t = 0.
Proof.
  rewrite /same_text. intros H. match goal with |- (if ?d then _ else _) = _ => destruct d end; last done.
  subst. done.
Qed.

Section Memory.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* A data pointer is only used after the lengths have agreed.
     The bytes can come from either the payload or a UTF-8 cache. *)
  Definition ue_buffer k s P :=
    (□ (P -∗ ∃ α xs, ⌜s = byte_val <$> xs⌝ ∗ k ↦{α} scan_bytes xs ∗
      (k ↦{α} scan_bytes xs -∗ P)))%I.

  Lemma ue_payload p x s :
    class_width (ui_class x) = ByteWidth -> uj_text x s ->
    ⊢ ue_buffer (ui_payload p x) s (uj_source p x).
  Proof.
    intros Hwidth [_ [Hfit Hbytes]]. iIntros "!> (%Hshape & Ha & Hb & Hc & Hdata)".
    have Hfits := uj_representable _ _ Hfit. rewrite Hwidth in Hfits.
    have [xs [Hs Hxs]] := uo_octets _ Hfits. rewrite /uj_units Hwidth Hxs in Hbytes.
    iExists (ui_share x), xs. iSplit; first done.
    iEval (rewrite Hbytes) in "Hdata". iFrame "Hdata".
    iIntros "Hdata". iEval (rewrite -Hbytes) in "Hdata". by iFrame.
  Qed.

  Lemma ue_buffer_frame k s P R :
    ue_buffer k s P -∗ ue_buffer k s (R ∗ P).
  Proof.
    iIntros "#Hloan !> [HR HP]". iDestruct ("Hloan" with "HP") as (α xs Hxs) "[Hbytes Hback]".
    iExists α, xs. iFrame "Hbytes". iSplit; first done.
    iIntros "Hbytes". iFrame "HR". by iApply "Hback".
  Qed.

  Lemma wp_ue_memcmp cmp P k s q β bs i :
    character_count (byte_val <$> bs) = character_count s ->
    val_to_Z i u64 = Some (character_count s) ->
    mem_compare cmp -∗ ue_buffer k s P -∗ P -∗ q ↦{β} scan_bytes bs -∗
    WP mem_compare_call cmp k q i {{ v, P ∗ q ↦{β} scan_bytes bs ∗
      ∃ z, ⌜val_to_Z v i32 = Some z ∧
        bool_to_Z (bool_decide (z = 0)) = same_text s (byte_val <$> bs)⌝ }}.
  Proof.
    iIntros (Hlen Hi) "#Hcmp #Hloan HP Hstr". iDestruct ("Hloan" with "HP") as
      (α xs Hxs) "[Hxs Hback]". subst s.
    rewrite /character_count !length_fmap in Hlen Hi.
    iApply (wp_wand with "(Hcmp [] [] Hxs Hstr)"); [iPureIntro; lia|done|].
    iIntros (v) "(Hxs & Hstr & %z & %Hz)".
    iDestruct ("Hback" with "Hxs") as "$". iFrame "Hstr".
    iExists z. iPureIntro. destruct Hz as [Hv Hsign]. split; first done. by apply ue_byte_match.
  Qed.
End Memory.
