From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Representation Memory.
From SnakeEyes.CAPI Require Import WideText CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeData UnicodeAllocation UnicodeDecode
  UTF8Frame UTF8Allocation UTF8Full ASCIIBuffer CompactASCII CompactClients SequenceCheck Increment
  ASCIIConsumer UnicodeAllocator UnicodeNewStorage UnicodeUnit UCS4ASCII WideCharCode WideCharFrame
  WideCharCall WideCharCheck WideCharWorker WideCharKnown WideCharASCII.
Require SnakeEyes.Examples.Stateful.Code SnakeEyes.Examples.WideText.Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition ascii_export t links new encode u s dst old :=
    (WP wide_transfer encode u NULL_loc (i2v (-1) i64) {{ size,
      ⌜val_to_Z size i64 = Some (character_count s + 1)%Z⌝ ∗
      WP wide_transfer encode u dst size {{ r, ⌜val_to_Z r i64 = Some (character_count s)⌝ ∗
        ascii_receipt token new u s ∗ ascii_wchar t links u s ∗
        target Wide dst (character_count s + 1) (Some old) (terminated s) }} }})%I.

  Lemma wp_ascii_export t links new encode into u s dst old :
    fntbl_entry encode (Examples.WideText.Code.impl_client_wide into) -∗
    fntbl_entry into (wchar_export t false) -∗ wa_checks t -∗
    ascii_receipt token new u s -∗ ascii_wchar t links u s -∗
    target Wide dst (character_count s + 1) (Some old) [] -∗
    ascii_export t links new encode u s dst old.
  Proof.
    iIntros "Hencode Hinto Hchecks Hreceipt Hrow Htarget".
    iDestruct (ascii_status with "Hreceipt") as "[Hstatus Hclose]".
    iPoseProof (wp_client_wide_query_copy t links encode into u _ _ s dst (i2v (-1) i64) (-1)
      old ltac:(done) with "Hencode Hinto Hchecks [$Hstatus $Hrow] Htarget") as "Hquery".
    iApply (wp_wand with "Hquery"). iIntros (size) "[$ Hcopy]".
    iApply (wp_wand with "Hcopy"). iIntros (r) "($ & [Hstatus $] & $)".
    by iApply ("Hclose" with "Hstatus").
  Qed.

  (* A generated stateful decoder client creates an ASCII object, then
     a generated wide-text client queries and copies that same object.
     On allocation failure the destination is still entirely untouched. *)
  Theorem wp_allocated_ascii_then_wide new h N rt tbl refs flags e links copy
      client api core t encode into p iv errors out saved a b tl dst old R S :
    let s := a :: b :: tl in
    val_to_Z iv i64 = Some (character_count s) -> Forall ascii_range s ->
    feature flags (1 ≪ 28) = true -> character_count s < max_int i64 ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry encode (Examples.WideText.Code.impl_client_wide into) -∗
    fntbl_entry into (wchar_export t false) -∗ wa_checks t -∗
    fntbl_entry (wc_length t) impl_unicode_get_widechar_size -∗
    wc_entries t links (CompactData true) ByteWidth -∗
    scan_limit p s -∗ byte_buffer p s -∗ count_slot out saved -∗
    target Wide dst (character_count s + 1) (Some old) [] -∗
    new_services token new h (uw_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    WP stateful_call client p iv errors out {{ ascii_result p s out saved
      (R ∗ new_state new refs flags ∗ target Wide dst (character_count s + 1) (Some old) [])
      (λ u, S ∗ new_state new (incremented refs) flags ∗
        ascii_export t links new encode u s dst old) }}.
  Proof.
    intros s. iIntros (Hi Hall Hflags Hbound) "Hctor Hapi Hcore Hscan Hdata
      Hencode Hinto Hchecks Hlen Hentries Hlimit Hp Hslot Htarget Hservices Hstate Hpaths".
    iApply (wp_allocated_ascii_then token new h N rt tbl refs flags e links copy
      client api core p iv errors out saved a b tl R S _ _ Hi Hall Hflags
      with "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hslot Htarget Hservices Hstate Hpaths").
    iIntros (u) "Hfresh Hreceipt Htarget".
    iDestruct (ascii_wchar_storage _ _ _ _ _ _ Hbound with "Hlen Hentries Hfresh Hreceipt")
      as "[Hreceipt Hstore]".
    iApply (ascii_storage_map with "Hstore"). iIntros "Hrow".
    by iApply (wp_ascii_export with "Hencode Hinto Hchecks Hreceipt Hrow Htarget").
  Qed.
End Roundtrip.
