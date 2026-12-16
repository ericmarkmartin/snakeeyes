From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import SequenceCheck Increment UnicodeClass UnicodeAllocation
  UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeData UnicodeMaximum UnicodeModifiable
  UnicodeReadFrame UnicodeReadBounds UnicodeReadHit UnicodeWrite UnicodeMutable UnicodePrivate
  UnicodeFill.
From SnakeEyes.Examples.StringMutation Require Import Code Fill.

Local Open Scope Z_scope.

Lemma selected_class_limit ch : ch ≤ 1114111 -> ch ≤ class_limit (storage_for ch).
Proof. rewrite /storage_for. intros Hmax. repeat case_decide; simpl; lia. Qed.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* PyUnicode_New belongs to the implementation side. The caller of
     the Limited API wrapper can obtain the only reference here and
     pass it directly to the loop, even when no payload byte is known. *)
  Theorem wp_allocate_fill new h alloc N rt tbl refs flags e m read links client get write
      nv jv cv n index ch (R S : iProp Σ) :
    val_to_Z nv i64 = Some n -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch ≤ 1114111 -> 0 ≤ index < n ->
    feature flags (1 ≪ 28) = true -> nu_type new = mo_base m ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write (storage_for ch) -∗ fntbl_entry get (char_read_body read) -∗
    char_checks read -∗ char_entries read links (CompactData (class_ascii (storage_for ch))) -∗
    new_services token new h alloc N rt tbl -∗ new_state new refs flags -∗ new_paths new h R S -∗
    WP Call (Val alloc) [Val nv; Val cv] {{
      unicode_space (R ∗ new_state new refs flags) (λ p,
        S ∗ low_count (nu_type new) (incremented refs) ∗ private_shell token p (storage_for ch) n ∗
        WP fill_read client p nv jv cv {{ v, ⌜val_to_Z v u32 = Some ch⌝ ∗
          filled_row p (mo_base m) (storage_for ch) flags (Z.to_nat n) ch }}) }}.
  Proof.
    iIntros (Hn Hj Hch Hmax Hindex Hflags Hbase) "Hfn Hwrite Hget Hchecks Hentries
      [Halloc Hmalloc] [Hflags Hrefs] Hpaths".
    iPoseProof (dispatch_unicode_malloc with "Hmalloc") as "Hapi".
    iPoseProof (wp_new_allocated token new h alloc nv cv n ch refs R S Hn Hch ltac:(lia) Hmax
      with "Halloc Hapi Hrefs Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[[Hnull [HR Hrefs]]|Hok]".
    - iLeft. by iFrame.
    - iRight. iDestruct "Hok" as (p Hp) "(Htest & Howner & Hrefs & HS)".
      iDestruct (new_owner_private token new p (storage_for ch) n flags ltac:(lia) Hflags
        with "Hflags Howner") as "[Hshell Hrow]".
      iExists p. iFrame "Htest Hrefs HS Hshell". iSplit; first done.
      iEval (rewrite Hbase) in "Hrow".
      set data := replicate (Z.to_nat n) (@None Z).
      have Hlen : length data = Z.to_nat n by rewrite /data length_replicate.
      have Heq : Z.of_nat (length data) = n by rewrite Hlen Z2Nat.id; lia.
      rewrite -Hlen.
      iApply (wp_fill_mutable e m read links client get write p nv jv cv index ch
        (storage_for ch) flags data with "Hfn Hwrite Hget Hchecks Hentries Hrow");
        [by rewrite Heq|done|done|by apply selected_class_limit|by rewrite Heq].
  Qed.
End Allocation.
