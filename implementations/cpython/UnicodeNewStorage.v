From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import Increment SequenceCheck UnicodeNewFrame UnicodeClass
  UnicodeAllocation UnicodeAllocator UnicodeAllocatedRows UnicodeRows.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition new_services e h api N rt tbl :=
    (new_entries e h api ∗ unicode_malloc token N rt tbl e)%I.

  Definition new_state e refs flags :=
    (type_flags (nu_type e) flags ∗ low_count (nu_type e) refs)%I.

  Definition new_live e refs flags S c n p :=
    (S ∗ new_state e (incremented refs) flags ∗ new_receipt token e p c n)%I.

  (* The client can frame the allocation ticket and both counts around
     the store and subsequent read. A failed allocation retains the
     original type count and the caller's error resources. *)
  Lemma wp_new_storage e h api N rt tbl v u n m refs flags R S (W : loc -> iProp Σ) :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    0 < n -> m ≤ 1114111 ->
    new_services e h api N rt tbl -∗ new_state e refs flags -∗ new_paths e h R S -∗
    (∀ p, type_flags (nu_type e) flags -∗ new_owner token e p (storage_for m) n -∗
      type_flags (nu_type e) flags ∗ new_receipt token e p (storage_for m) n ∗ W p) -∗
    WP Call (Val api) [Val v; Val u] {{
      unicode_space (R ∗ new_state e refs flags)
        (λ p, W p ∗ new_live e refs flags S (storage_for m) n p) }}.
  Proof.
    iIntros (Hv Hu Hn Hm) "[Hentries Hmalloc] [Hflags Hrt] Hfail Hopen".
    iPoseProof (dispatch_unicode_malloc with "Hmalloc") as "Hapi".
    iPoseProof (wp_new_allocated _ _ _ _ _ _ _ _ refs _ _ Hv Hu Hn Hm
      with "Hentries Hapi Hrt Hfail") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[[Hnull [HR Hrt]]|Hok]".
    - iLeft. by iFrame.
    - iRight. iDestruct "Hok" as (p Hp) "(Htest & Howner & Hrt & HS)".
      iDestruct ("Hopen" with "Hflags Howner") as "(Hflags & Hreceipt & Hrow)".
      iExists p. by iFrame.
  Qed.

  Lemma wp_new_wide e h api N rt tbl u n refs flags R S :
    val_to_Z u u32 = Some n -> 256 ≤ n ≤ 1114111 ->
    feature flags (1 ≪ 28) = true ->
    new_services e h api N rt tbl -∗ new_state e refs flags -∗ new_paths e h R S -∗
    WP Call (Val api) [Val (i2v 1 i64); Val u] {{
      unicode_space (R ∗ new_state e refs flags)
        (λ p, fresh_wide n p ∗ new_live e refs flags S (storage_for n) 1 p) }}.
  Proof.
    iIntros (Hu Hn Hflags) "Hservices Hstate Hfail".
    iApply (wp_new_storage _ _ _ _ _ _ _ _ 1 n with "Hservices Hstate Hfail");
      [done|done|done|lia|].
    iIntros (p) "Hflags Howner". iApply (new_owner_wide with "Hflags Howner"); [lia|done].
  Qed.

  Lemma wp_new_ascii e h api N rt tbl iv data refs flags R S :
    val_to_Z iv i64 = Some (character_count data) -> 0 < character_count data ->
    feature flags (1 ≪ 28) = true ->
    new_services e h api N rt tbl -∗ new_state e refs flags -∗ new_paths e h R S -∗
    WP Call (Val api) [Val iv; Val (i2v 127 u32)] {{
      unicode_space (R ∗ new_state e refs flags)
        (λ p, fresh_ascii data p ∗ new_live e refs flags S CompactASCII (character_count data) p) }}.
  Proof.
    iIntros (Hv Hn Hflags) "Hservices Hstate Hfail".
    iApply (wp_new_storage _ _ _ _ _ _ _ _ (character_count data) 127
      with "Hservices Hstate Hfail"); [done|done|done|done|].
    iIntros (p) "Hflags Howner". by iApply (new_owner_ascii with "Hflags Howner").
  Qed.
End Storage.
