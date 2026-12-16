From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text Representation Memory.
From SnakeEyes.CAPI Require Import Indexed CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeFromCode
  UnicodeData UnicodeAllocation UnicodeChar UnicodeOrdinal CharWrite
  UnicodeDecode UTF8Frame UTF8Allocation UTF8Full ASCIIBuffer CompactOrdinal CompactASCII CompactClients
  UnicodeReadFrame UnicodeReadBounds UnicodeReadHit UnicodeReadClients UnicodeRows UnicodeRoundtrip
  SequenceCheck UnicodeClass UnicodeAllocator UnicodeNewStorage.
Require SnakeEyes.Examples.Text.Code SnakeEyes.Examples.Stateful.Code.

Local Open Scope Z_scope.

Section AllocatedClients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  (* These calls use the object allocator table, the generic object
     initializer and the extracted PyUnicode_New, including the exact
     allocation sizes for a one-element record in each width. *)
  Theorem wp_allocated_wide_then_read new h N rt tbl refs flags o e links client api read reader lookup
      pval n R S :
    val_to_Z pval i32 = Some n -> 256 ≤ n ≤ 1114111 ->
    feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Examples.Text.Code.impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    data_entries (ch_data e) links (CompactData false) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData false) -∗
    new_services token new h (ch_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    WP Call (Val client) [Val pval] {{ v,
      ⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∨
      ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗
        new_live token new refs flags S (storage_for n) 1 p ∗
        WP call_index reader p (i2v 0 i64) {{ r,
          ⌜val_to_Z r u32 = Some n⌝ ∗ wide_row n p }} }}.
  Proof.
    iIntros (Hv Hn Hflags) "Hctor Hapi Hchar Hkind Hdata Hreader Hlookup Hchecks Hentries
      Hservices Hstate Hpaths".
    iApply (wp_wide_then_read_with o e links client api read reader lookup pval n _ _ Hv Hn
      with "Hctor Hapi Hchar Hkind Hdata Hreader Hlookup Hchecks Hentries").
    iIntros (u Hu).
    iPoseProof (wp_new_wide _ _ _ _ _ _ _ _ _ _ _ _ _ Hu Hn Hflags
      with "Hservices Hstate Hpaths") as "Halloc".
    iApply (wp_success_space with "Halloc"). iIntros (p) "[$ Hlive] Hread". by iFrame.
  Qed.

  Theorem wp_allocated_ascii_then_read new h N rt tbl refs flags e links copy
      client api core read reader lookup p iv errors out saved a b tl j i c R S :
    val_to_Z iv i64 = Some (character_count (a :: b :: tl)) ->
    Forall ascii_range (a :: b :: tl) -> val_to_Z j i64 = Some i ->
    at_index (a :: b :: tl) i = Some c -> feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData true) -∗
    scan_limit p (a :: b :: tl) -∗ byte_buffer p (a :: b :: tl) -∗ count_slot out saved -∗
    new_services token new h (uw_new e) N rt tbl -∗
    new_state new refs flags -∗ new_paths new h R S -∗
    WP stateful_call client p iv errors out {{ ascii_result p (a :: b :: tl) out saved
      (R ∗ new_state new refs flags)
      (λ u, new_live token new refs flags S CompactASCII (character_count (a :: b :: tl)) u ∗
        WP call_index reader u j {{ r,
          ⌜val_to_Z r u32 = Some c⌝ ∗ ascii_row (a :: b :: tl) u }}) }}.
  Proof.
    iIntros (Hi Hall Hj Hhit Hflags) "Hctor Hapi Hcore Hscan Hdata Hreader Hlookup Hchecks
      Hentries Hlimit Hp Hslot Hservices Hstate Hpaths".
    iApply (wp_ascii_then_read_with e links copy client api core read reader lookup
      p iv errors out saved a b tl j i c _ _ Hi Hall Hj Hhit
      with "Hctor Hapi Hcore Hscan Hdata Hreader Hlookup Hchecks Hentries Hlimit Hp Hslot").
    have Hcount : 0 < character_count (a :: b :: tl) by rewrite /character_count /=; lia.
    iPoseProof (wp_new_ascii _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hcount Hflags
      with "Hservices Hstate Hpaths") as "Halloc".
    iApply (wp_success_space with "Halloc"). iIntros (u) "[$ Hlive] Hread". by iFrame.
  Qed.
End AllocatedClients.
