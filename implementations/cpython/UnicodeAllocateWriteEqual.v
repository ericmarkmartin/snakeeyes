From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import ASCIIMask SequenceCheck Increment UnicodeClass UnicodeAllocation
  UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeModifiable UnicodeWrite UnicodeAllocateFill
  UnicodeEqual UnicodeEqualClients UnicodeMutableEqual UnicodeWriteEqualPair UnicodeWriteEqualTwice.
From SnakeEyes.Examples.WriteEqual Require Import Code.

Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Allocation is in the CPython harness. Its success continuation
     runs the writer once and the generated Limited API client twice.
     Both input buffers also survive an allocation failure. *)
  Theorem wp_allocate_write_equal new h alloc N rt tbl refs flags client store equal
      writer m links e views data cv q nv ch β bs a δ ab (R S : iProp Σ) :
    val_to_Z cv u32 = Some ch -> 128 ≤ ch ≤ 1114111 ->
    surrogate ch = false -> byte_val <$> bs = utf8_char ch ++ [98] ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    byte_val <$> ab = [97;98] ->
    feature flags (1 ≪ 28) = true -> nu_type new = mo_base m ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries writer m links store (storage_for ch) -∗
    ue_models equal e -∗ private_entries e views data (storage_for ch) -∗ ue_readers e -∗
    q ↦{β} scan_bytes bs -∗ a ↦{δ} scan_bytes ab -∗
    new_services token new h alloc N rt tbl -∗ new_state new refs flags -∗ new_paths new h R S -∗
    WP Call (Val alloc) [Val (i2v 2 i64); Val cv] {{
      unicode_space
        (R ∗ new_state new refs flags ∗ q ↦{β} scan_bytes bs ∗ a ↦{δ} scan_bytes ab)
        (λ p, S ∗ low_count (nu_type new) (incremented refs) ∗
          private_ticket token p (storage_for ch) 2 ∗
          compare_twice p (mo_base m) (storage_for ch) flags client store cv q nv β bs a δ ab) }}.
  Proof.
    iIntros (Hch [Hlo Hhi] Hsurrogate Hbs Hn Hab Hflags Hbase)
      "Hfn Hwrite Hequal Hentries Hread Hbytes Hab [Halloc Hmalloc] [Hflags Hrefs] Hpaths".
    have Hc : class_ascii (storage_for ch) = false.
    { rewrite /storage_for. repeat case_decide; try done; lia. }
    iPoseProof (dispatch_unicode_malloc with "Hmalloc") as "Hapi".
    iPoseProof (wp_new_allocated token new h alloc (i2v 2 i64) cv 2 ch refs R S
      ltac:(done) Hch ltac:(done) Hhi with "Halloc Hapi Hrefs Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[[Hnull [HR Hrefs]]|Hok]".
    - iLeft. by iFrame.
    - iRight. iDestruct "Hok" as (p Hp) "(Htest & Howner & Hrefs & HS)".
      iDestruct (new_uncached token new p _ 2 flags Hc ltac:(done) Hflags with "Hflags Howner")
        as "(Hticket & Hcache & Hrow)".
      iExists p. iFrame "Htest Hrefs HS Hticket". iSplit; first done.
      iEval (rewrite Hbase) in "Hrow".
      iApply (wp_write_equal_twice client store equal writer m links e views data
        p cv q nv ch (storage_for ch) flags β bs a δ ab Hc Hch
        (conj Hlo (selected_class_limit _ Hhi)) Hsurrogate Hbs Hn Hab
        with "Hfn Hwrite Hequal Hentries Hread Hrow Hcache Hbytes Hab").
  Qed.
End Allocate.
