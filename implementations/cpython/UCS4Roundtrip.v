From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Representation Memory.
From SnakeEyes.CAPI Require Import WideText CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeData UnicodeAllocation UnicodeDecode
  UTF8Frame UTF8Allocation UTF8Full ASCIIBuffer CompactASCII CompactClients SequenceCheck Increment
  ASCIIConsumer UnicodeAllocator UnicodeNewStorage UCS4Code UCS4Frame UCS4Header UCS4Entry UCS4ASCII UCS4Into.
Require SnakeEyes.Examples.Stateful.Code SnakeEyes.Examples.WideText.Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  (* Sequence two actual generated clients. The UTF-8 worker supplies
     the complete input row for AsUCS4, with the original allocation
     serving both as byte storage and as the liveness witness. *)
  Theorem wp_allocated_ascii_then_ucs4 new h N rt tbl refs flags e links copy
      client api core t encode into file bad transfer_core p iv errors out saved
      a b tl dst cv fv cap flag old R S :
    let s := a :: b :: tl in
    val_to_Z iv i64 = Some (character_count s) -> Forall ascii_range s ->
    feature flags (1 ≪ 28) = true -> character_count s < max_int i64 ->
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    character_count (required (bool_decide (flag ≠ 0)) s) ≤ cap ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry encode (Examples.WideText.Code.impl_client_ucs4 into) -∗
    fntbl_entry into (impl_PyUnicode_AsUCS4 file bad transfer_core) -∗
    fntbl_entry transfer_core (ucs_body t) -∗ ucs_entries t links (CompactData true) -∗
    scan_limit p s -∗ byte_buffer p s -∗ count_slot out saved -∗
    target UCS4 dst cap (Some old) [] -∗
    new_services token new h (uw_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    WP stateful_call client p iv errors out {{ ascii_result p s out saved
      (R ∗ new_state new refs flags ∗ target UCS4 dst cap (Some old) [])
      (λ u, S ∗ new_state new (incremented refs) flags ∗ ascii_receipt token new u s ∗
        WP transfer encode u dst cv fv {{ r, ⌜r = val_of_loc dst⌝ ∗ ascii_transfer t links u s ∗
          target UCS4 dst cap (Some old) (required (bool_decide (flag ≠ 0)) s) }}) }}.
  Proof.
    intros s. iIntros (Hi Hall Hflags Hbound Hcv Hfv Hfits) "Hctor Hapi Hcore Hscan Hdata
      Hencode Hinto Htransfer Hentries Hlimit Hp Hslot Htarget Hservices Hstate Hpaths".
    iApply (wp_allocated_ascii_then token new h N rt tbl refs flags e links copy
      client api core p iv errors out saved a b tl R S _ _ Hi Hall Hflags
      with "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hslot Htarget Hservices Hstate Hpaths").
    iIntros (u) "Hfresh Hreceipt Htarget".
    iDestruct (ascii_transfer_storage _ _ _ _ _ _ Hbound with "Hentries Hfresh Hreceipt")
      as "[Hreceipt Hstore]".
    iApply (ascii_storage_map with "Hstore"). iIntros "Hrow". iFrame "Hreceipt".
    by iApply (wp_client_ucs4_into _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hcv Hfv Hfits with "Hencode Hinto Htransfer Hrow Htarget").
  Qed.
End Roundtrip.
