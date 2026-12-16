From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation Memory.
From SnakeEyes.CAPI Require Import CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeData UnicodeAllocation UnicodeDecode
  UTF8Frame UTF8Allocation UTF8Full ASCIIBuffer ASCIIStorage CompactASCII CompactClients SequenceCheck
  Increment UnicodeAllocator UnicodeNewStorage UnicodeUnit UnicodeClass UnicodeInline UnicodeRecord
  UnicodeAllocatedRows UnicodeRows UCS4ASCII UCS4Header.
Require SnakeEyes.Examples.Stateful.Code.

Local Open Scope Z_scope.

Section Consumer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S F : iProp Σ) (K : loc -> iProp Σ).

  Definition ascii_result_row p s :=
    (ucs_header p (CompactData true) ByteWidth (character_count s) ∗
     ascii_content (inline_data p true) s ∗
     canonical_zero (new_end p CompactASCII (character_count s)) ByteWidth)%I.

  Lemma ascii_result_storage new p s :
    fresh_ascii s p -∗ new_receipt token new p CompactASCII (character_count s) -∗
    ascii_receipt token new p s ∗ ascii_storage s (λ u, ascii_result_row u s) p.
  Proof.
    iIntros "Hfresh Hreceipt".
    iApply (ascii_prepare_storage with "Hfresh Hreceipt"). by iIntros "$ $ $".
  Qed.

  Lemma ascii_storage_map s u K (L : loc -> iProp Σ) :
    ascii_storage s K u -∗ (K u -∗ L u) -∗ ascii_storage s L u.
  Proof.
    iIntros "(%old & %Hlayout & Hheader & Hbytes & Hfinish) Hnext".
    iExists old. iFrame "Hheader Hbytes". iSplit; first done.
    iIntros "Hheader Hcontents". by iApply ("Hnext" with "(Hfinish Hheader Hcontents)").
  Qed.

  (* The decoder and constructor together supply the header, payload,
     trailing zero and ownership ticket. F stays untouched on failure. *)
  Theorem wp_allocated_ascii_then new h N rt tbl refs flags e links copy
      client api core p iv errors out saved a b tl R S F K :
    let s := a :: b :: tl in
    val_to_Z iv i64 = Some (character_count s) -> Forall ascii_range s ->
    feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    scan_limit p s -∗ byte_buffer p s -∗ count_slot out saved -∗ F -∗
    new_services token new h (uw_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    (∀ u, fresh_ascii s u -∗ new_receipt token new u CompactASCII (character_count s) -∗ F -∗
      ascii_storage s K u) -∗
    WP stateful_call client p iv errors out {{ ascii_result p s out saved
      (R ∗ new_state new refs flags ∗ F)
      (λ u, S ∗ new_state new (incremented refs) flags ∗ K u) }}.
  Proof.
    intros s. iIntros (Hi Hall Hflags) "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hslot
      HF Hservices Hstate Hpaths Hnext".
    iApply (wp_client_ascii_storage _ _ _ _ _ _ _ _ _ _ _ a b tl _ _ Hi Hall
      with "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hslot").
    have Hcount : 0 < character_count s by rewrite /character_count /s /=; lia.
    iPoseProof (wp_new_ascii _ _ _ _ _ _ _ _ s _ _ _ _ Hi Hcount Hflags
      with "Hservices Hstate Hpaths") as "Halloc".
    iApply (wp_wand with "Halloc"). iIntros (v) "[[Hnull HR]|Hok]".
    - iLeft. iDestruct "HR" as "[HR Hstate]". by iFrame.
    - iRight. iDestruct "Hok" as (u Hu) "(Htest & Hfresh & HS & Hstate & Hreceipt)".
      iPoseProof ("Hnext" with "Hfresh Hreceipt HF") as "Hstore".
      iExists u. iFrame "Htest". iSplit; first done.
      iDestruct "Hstore" as (bytes Hlayout) "(Hheader & Hbytes & Hfinish)".
      iExists bytes. iFrame "Hheader Hbytes". iSplit; first done.
      iIntros "Hheader Hcontents". iFrame "HS Hstate".
      by iApply ("Hfinish" with "Hheader Hcontents").
  Qed.
End Consumer.
