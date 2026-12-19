From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell ASCIIMask
  UnicodeJoinSource UnicodeJoinProbe UnicodeEqualFrame UnicodeEqualFast UnicodeEqualBounds.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* The scanner starts after both size checks have passed. It has
     no access to the cache or the two fast-path length cells. *)
  Definition ue_scalar e p x s q β bs :=
    (□ ∀ a b c f Φ,
      ⌜ue_outside (character_count s) (character_count (byte_val <$> bs)) = false⌝ -∗
      pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗
      integer_field (f "len") i64 (character_count s) -∗ ue_loop_slots f -∗
      uj_source p x -∗ q ↦{β} scan_bytes bs -∗
      (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗
        f "len" ↦|it_layout i64| -∗ ue_loop_slots f -∗ uj_source p x -∗ q ↦{β} scan_bytes bs -∗
        Φ (i2v (equal_utf8 s (byte_val <$> bs)) i32)) -∗
      WPs Goto "#3" {{ ue_blocks e a b c f, Φ }})%I.

  Lemma wps_ue_guard e a b c f p x s q β bs Φ :
    reads_size (uj_source p x) (call_ptr (ue_length e) p) (character_count s) -∗
    ue_scalar e p x s q β bs -∗
    pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
    uj_source p x -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      uj_source p x -∗ q ↦{β} scan_bytes bs -∗ Φ (i2v (uncached_equal s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#2" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros "#Hlen #Hscalar Ha Hb Hc (Hascii & Hcache & Hslot & Hloop) Hs Hstr Hnext".
    ue_go. iApply (wps_uj_save with "Hlen Ha Hs Hslot"). iIntros "Ha Hs Hn".
    iPoseProof (read_ue_outside (f "len") c (character_count s)
      (character_count (byte_val <$> bs)) ltac:(apply Nat2Z.is_nonneg)
      ltac:(apply Nat2Z.is_nonneg)) as "#Htest".
    wps_bind. iApply ("Htest" with "[$Hn $Hc]"). iIntros (v Hv) "[Hn Hc]".
    destruct (ue_outside _ _) eqn:Hguard.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. ue_go. iApply wps_return.
      iPoseProof (forget_integer with "Hn") as "Hn".
      rewrite (ue_rejected _ _ Hguard).
      by iApply ("Hnext" with "Ha Hb Hc [$Hascii $Hcache $Hn $Hloop] Hs Hstr").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. ue_go.
      iApply ("Hscalar" with "[] Ha Hb Hc Hn Hloop Hs Hstr"); first done.
      iIntros "Ha Hb Hc Hn Hloop Hs Hstr". rewrite (proj2 (ue_pass _ _ Hguard)).
      by iApply ("Hnext" with "Ha Hb Hc [$Hascii $Hcache $Hn $Hloop] Hs Hstr").
  Qed.

  Lemma ue_no_scan e p x s q β bs :
    ue_outside (character_count s) (character_count (byte_val <$> bs)) = true ->
    ⊢ ue_scalar e p x s q β bs.
  Proof. intros H. iIntros "!>" (a b c f Φ Hguard). congruence. Qed.
End Guard.
