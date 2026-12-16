From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Payload UnicodeUnit UnicodeData
  UnicodeReadHit UCS4Room WideCharCode WideCharFrame WideCharHeader WideCharStorage WideCharWorker.

Local Open Scope Z_scope.

Lemma valid_prefix s xs tail : valid_text s -> terminated s = xs ++ tail -> valid_text xs.
Proof.
  intros Hs Hparts. have H := terminated_valid s Hs.
  by rewrite /valid_text Hparts Forall_app in H; destruct H.
Qed.

Section Row.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition wc_row e links h path width s :=
    (⌜character_count s < max_int i64 ∧ valid_text s⌝ ∗
      fntbl_entry (wc_length e) impl_unicode_get_widechar_size ∗
      □ wc_entries e links path width ∗
      unicode_length h (character_count s) ∗ char_location h path width ∗
      wchar_input (data_pointer h path) width s)%I.

  Lemma wp_wchar_length e links a h path width s Φ :
    pointer_word a h -∗ wc_row e links h path width s -∗
    (∀ v, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
      pointer_word a h -∗ wc_row e links h path width s -∗ Φ v) -∗
    WP Call (Val (wc_length e)) [@{expr} use{PtrOp} (Val a)] {{ Φ }}.
  Proof.
    iIntros "[%Ha Ha] (%Hs & #Hlen & #Hentries & Hn & Hloc & Hsrc) Hnext".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (read_widechar_size with "Hlen Hn"). iIntros (v Hv) "Hn".
    iApply ("Hnext" with "[//] [$Ha] [Hn Hloc Hsrc]"); first done. by iFrame "# ∗".
  Qed.

  (* The worker receives exactly the initialized prefix it will read.
     The prefix may end before, at, or just after the last code point. *)
  Lemma wp_wchar_prefix e links h path width s xs tail p v Φ :
    terminated s = xs ++ tail -> val_to_Z v i64 = Some (character_count xs) ->
    wc_row e links h path width s -∗ ucs_room p (length xs) -∗
    (wc_row e links h path width s -∗ p ↦ units Wide xs -∗ Φ VOID) -∗
    WP wide_transfer (wc_copy e) h p v {{ Φ }}.
  Proof.
    iIntros (Hparts Hv) "((%Hbound & %Hvalid) & #Hlen & #Hentries & Hn & Hloc & Hsrc) Hdst Hnext".
    iAssert (loc_in_bounds h 40) as "#Hb"; first by iDestruct "Hn" as "[$ _]".
    iDestruct (wchar_prefix _ _ _ _ _ Hparts with "Hsrc") as "((%Hd & %Hfit) & %q & Hsrc & Hclose)".
    iApply (wp_unicode_copy_as_widechar _ _ _ _ _ _ _ _ _ _ Hv Hd Hfit
      (valid_prefix _ _ _ Hvalid Hparts) with "Hentries Hb Hloc Hsrc Hdst").
    iIntros "Hloc Hsrc Hdst". iSpecialize ("Hclose" with "Hsrc").
    iApply ("Hnext" with "[-Hdst] Hdst"). iSplit; first done.
    iFrame "Hn Hloc Hclose Hlen Hentries".
  Qed.

  Definition wchar_count (y : loc) :=
    ((use{IntOp i64} (Val y)) +{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E.

  Lemma wp_wchar_count y n Φ :
    n < max_int i64 -> integer_field y i64 n -∗
    (∀ v, ⌜val_to_Z v i64 = Some (n+1)%Z⌝ -∗ integer_field y i64 n -∗ Φ v) -∗
    WP wchar_count y {{ Φ }}.
  Proof.
    iIntros (Hn) "Hy Hnext".
    rewrite /wchar_count. iApply wp_left_operand. iApply (wp_read_integer with "Hy").
    iIntros (v Hv) "Hy". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    have Hinc : n+1 ∈ i64.
    { have Hbound := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ n ≤ 2^63-1) in Hbound. change (n < 2^63-1) in Hn.
      change (-2^63 ≤ n+1 ≤ 2^63-1). lia. }
    iApply (wp_int_arithop _ _ _ _ n 1 (n+1)); [done|done|done|done|]. iIntros (u Hu). iNext.
    iApply ("Hnext" with "[] Hy"). by iPureIntro; eapply val_to_of_Z.
  Qed.
End Row.
