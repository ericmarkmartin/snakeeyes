From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask MemCompare
  UnicodeClass UnicodeJoinSource UnicodeJoinText UnicodeEqualFrame UnicodeEqualView
  UnicodeEqualBounds UnicodeEqualGuard UnicodeEqualStart.

Local Open Scope Z_scope.

Definition ue_quick x (saved : option text) s bytes :=
  class_ascii (ui_class x) = true ∨ is_Some saved ∨
  ue_outside (character_count s) (character_count bytes) = true.

Section Entry.
  Context `{!refinedcG Σ}.

  Definition ue_return p x s saved q β bs v :=
    (⌜val_to_Z v i32 = Some (ue_result x saved s (byte_val <$> bs))⌝ ∗
      uj_source p x ∗ ue_cache p x saved ∗ q ↦{β} scan_bytes bs)%I.

  (* All inputs follow the generated dispatcher. Only a cold
     non-ASCII input within the size guard needs the scalar loop. *)
  Lemma wp_ue_entry_layout api e views data p x s saved q β bs i :
    ue_layout_matches x s -> val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry api (ue_body e) -∗ ue_entries e views data x -∗
    ue_services e p x s saved q β bs -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr api (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hi) "Hapi Hentries Hservices Hs Hcache Hstr".
    iApply (wp_ue_frame _ _ _ _ _ _ _ Hi with "Hapi").
    iIntros (a b c f) "Ha Hb Hc Hstack".
    iApply (wps_ue_start_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx with
      "Hentries Hservices Ha Hb Hc Hstack Hs Hcache Hstr").
    iIntros "Ha Hb Hc Hstack Hs Hcache Hstr".
    rewrite /ue_post /ue_return. iFrame "Hs Hcache Hstr Hstack".
    iSplitL "Ha"; first by iApply forget_word.
    iSplitL "Hb"; first by iApply forget_word.
    iSplitL "Hc"; first by iApply forget_integer.
    iPureIntro. apply ue_result_word.
  Qed.

  Lemma wp_ue_entry api e views data p x s saved q β bs i :
    uj_text x s -> val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry api (ue_body e) -∗ ue_entries e views data x -∗
    ue_services e p x s saved q β bs -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr api (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    intros Hx. apply wp_ue_entry_layout. by apply ue_layout_text.
  Qed.

  Lemma ue_quick_services e p x s saved q β bs :
    ue_quick x saved s (byte_val <$> bs) ->
    mem_compare (ue_memcmp e) -∗ ue_services e p x s saved q β bs.
  Proof.
    rewrite /ue_quick /ue_services. destruct (class_ascii (ui_class x)), saved;
      try by intros _; iIntros "$".
    intros [H|[[t H]|H]]; try discriminate. iIntros "_". by iApply ue_no_scan.
  Qed.

  Theorem wp_PyUnicode_EqualToUTF8AndSize_quick api e views data p x s saved q β bs i :
    uj_text x s -> val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    ue_quick x saved s (byte_val <$> bs) ->
    fntbl_entry api (ue_body e) -∗ ue_entries e views data x -∗ mem_compare (ue_memcmp e) -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr api (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hi Hquick) "Hapi Hentries Hcmp Hs Hcache Hstr".
    iApply (wp_ue_entry _ _ _ _ _ _ _ _ _ _ _ _ Hx Hi with
      "Hapi Hentries [Hcmp] Hs Hcache Hstr").
    by iApply ue_quick_services.
  Qed.
End Entry.
