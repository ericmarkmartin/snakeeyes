From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation Memory.
From SnakeEyes.CAPI Require Import Binary CString StatefulDecode StringBuffers.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeData UnicodeAllocation UnicodeDecode
  UTF8Frame UTF8Full ASCIIBuffer SequenceCheck Increment ASCIIConsumer UnicodeInline
  UnicodeAllocator UnicodeNewStorage UCS4ASCII UTF8ViewApi UTF8ViewSlot UTF8ViewASCII UTF8ViewClients.
Require SnakeEyes.Examples.Stateful.Code SnakeEyes.Examples.StringBuffers.Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition ascii_borrow new encode u s q old :=
    (WP call_pair encode u q {{ v,
      ascii_receipt token new u s ∗ view_written q old (character_count s) ∗
      read_loan (inline_data u true) s v (ascii_result_row u s) }})%I.

  Theorem wp_ascii_borrow new encode api env u s q old :
    fntbl_entry encode (Examples.StringBuffers.Code.impl_client_utf8 api) -∗
    view_api_entries api env -∗ ascii_receipt token new u s -∗ ascii_result_row u s -∗
    size_out q old None -∗ ascii_borrow new encode u s q old.
  Proof.
    iIntros "Hencode Hentries (Ha & Hobj & Hlo & Hhi & Hhash & Htoken & Hpad & Htype) Hrow Hslot".
    iPoseProof (inline_view_kept with "Hrow") as "Hkept".
    iPoseProof (wp_client_utf8_hot with "Hencode Hentries Htype Hkept Hslot") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(Htype & $ & $)". by iFrame.
  Qed.

  (* The scanner and allocator supply the exact bytes and NUL consumed
     by the generated string-buffer client. Neither an encoder nor an
     exception helper must be linked on this successful export. *)
  Theorem wp_allocated_ascii_then_utf8 new h N rt tbl refs flags e links copy
      client api core encode into env p iv errors out saved a b tl q old R S :
    let s := a :: b :: tl in
    val_to_Z iv i64 = Some (character_count s) -> Forall ascii_range s ->
    feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry encode (Examples.StringBuffers.Code.impl_client_utf8 into) -∗
    view_api_entries into env -∗
    scan_limit p s -∗ byte_buffer p s -∗ count_slot out saved -∗ size_out q old None -∗
    new_services token new h (uw_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    WP stateful_call client p iv errors out {{ ascii_result p s out saved
      (R ∗ new_state new refs flags ∗ size_out q old None)
      (λ u, S ∗ new_state new (incremented refs) flags ∗ ascii_borrow new encode u s q old) }}.
  Proof.
    intros s. iIntros (Hi Hall Hflags) "Hctor Hapi Hcore Hscan Hdata
      Hencode Hentries Hlimit Hp Hcount Hslot Hservices Hstate Hpaths".
    iApply (wp_allocated_ascii_then token new h N rt tbl refs flags e links copy
      client api core p iv errors out saved a b tl R S _ _ Hi Hall Hflags
      with "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hcount Hslot Hservices Hstate Hpaths").
    iIntros (u) "Hfresh Hreceipt Hslot".
    iDestruct (ascii_result_storage with "Hfresh Hreceipt") as "[Hreceipt Hstore]".
    iApply (ascii_storage_map with "Hstore"). iIntros "Hrow".
    by iApply (wp_ascii_borrow with "Hencode Hentries Hreceipt Hrow Hslot").
  Qed.
End Roundtrip.
