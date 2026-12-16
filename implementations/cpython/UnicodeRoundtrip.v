From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text Representation.
From SnakeEyes.CAPI Require Import Indexed CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeFromCode
  UnicodeData UnicodeAllocation UnicodeChar UnicodeOrdinal CharWrite
  UnicodeDecode UTF8Frame UTF8Allocation UTF8Full ASCIIBuffer CompactOrdinal CompactASCII CompactClients
  UnicodeReadFrame UnicodeReadBounds UnicodeReadHit UnicodeReadClients UnicodeRows.
Require SnakeEyes.Examples.Text.Code SnakeEyes.Examples.Stateful.Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma wp_success_space e R K L :
    WP e {{ unicode_space R K }} -∗
    (∀ p, K p -∗ L p) -∗ WP e {{ unicode_space R L }}.
  Proof.
    iIntros "Hwp Hlift". iApply (wp_wand with "Hwp").
    iIntros (v) "[Hfail|Hok]"; first by iLeft. iRight.
    iDestruct "Hok" as (p Hp) "[Htest HK]". iExists p. iFrame "Htest".
    iSplit; first done. by iApply "Hlift".
  Qed.

  (* Two generated clients, sequenced by the caller. Even an isolated
     surrogate survives a two-byte write followed by a four-byte result. *)
  Theorem wp_wide_then_read_with o e links client api read reader lookup pval n R (S : loc -> iProp Σ) :
    val_to_Z pval i32 = Some n -> 256 ≤ n ≤ 1114111 ->
    fntbl_entry client (Examples.Text.Code.impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    data_entries (ch_data e) links (CompactData false) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData false) -∗
    (∀ u, ⌜val_to_Z u u32 = Some n⌝ -∗ WP allocate_character e u {{
      unicode_space R (λ p, fresh_wide n p ∗
        (WP call_index reader p (i2v 0 i64) {{ r,
          ⌜val_to_Z r u32 = Some n⌝ ∗ wide_row n p }} -∗ S p)) }}) -∗
    WP Call (Val client) [Val pval] {{ v,
      ⌜v = val_of_loc NULL_loc⌝ ∗ R ∨
      ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗ S p }}.
  Proof.
    iIntros (Hv Hn) "Hctor Hapi Hchar Hkind Hdata Hreader Hlookup Hchecks Hentries Halloc".
    iApply (wp_client_wide_storage _ _ _ _ _ _ _ _ Hv Hn
      with "Hctor Hapi Hchar Hkind Hdata").
    iIntros (u Hu). iApply (wp_wand with "(Halloc [//])").
    iIntros (v) "[[Hnull HR]|Hok]".
    - iLeft. iFrame "Hnull". iLeft. by iFrame.
    - iRight. iDestruct "Hok" as (p Hp) "(Htest & Hfresh & Hfinish)".
      iExists p. iFrame "Htest". iSplit; first done.
      iDestruct (fresh_wide_storage with "Hfresh") as "(Hheader & Hcell & Hpublish)".
      iFrame "Hheader Hcell". iIntros (w Hw) "Hheader Hcell".
      iPoseProof ("Hpublish" with "[] Hheader Hcell") as "Hrow"; first done.
      iRight. iExists p. iSplit; first by iPureIntro; split; [done|apply Hp].
      iApply "Hfinish". by iApply (wp_client_read_row read links reader lookup p _ 0 [n] _ _ n
        with "Hreader Hlookup Hchecks Hentries Hrow").
  Qed.

  (* The scan initializes every slot. A successful caller can read any
     one of them, including a NUL embedded in the sized input. *)
  Theorem wp_ascii_then_read_with e links copy client api core read reader lookup
      p iv errors out saved a b tl j i c R (S : loc -> iProp Σ) :
    val_to_Z iv i64 = Some (character_count (a :: b :: tl)) ->
    Forall ascii_range (a :: b :: tl) -> val_to_Z j i64 = Some i ->
    at_index (a :: b :: tl) i = Some c ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData true) -∗
    scan_limit p (a :: b :: tl) -∗ byte_buffer p (a :: b :: tl) -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R
      (λ u, fresh_ascii (a :: b :: tl) u ∗ (WP call_index reader u j {{ r,
        ⌜val_to_Z r u32 = Some c⌝ ∗ ascii_row (a :: b :: tl) u }} -∗ S u)) }} -∗
    WP stateful_call client p iv errors out {{ ascii_result p (a :: b :: tl) out saved R S }}.
  Proof.
    iIntros (Hi Hall Hj Hhit) "Hctor Hapi Hcore Hscan Hdata Hreader Hlookup Hchecks Hentries
      Hlimit Hp Hslot Halloc".
    iApply (wp_client_ascii_storage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hall
      with "Hctor Hapi Hcore Hscan Hdata Hlimit Hp Hslot").
    iApply (wp_wand with "Halloc"). iIntros (v) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "(Htest & Hfresh & Hfinish)".
    iExists u. iFrame "Htest". iSplit; first done.
    iDestruct (fresh_ascii_storage with "Hfresh") as (old Hold)
      "(Hheader & Hcell & Hpublish)".
    iExists old. iFrame "Hheader Hcell". iSplit; first done.
    iIntros "Hheader Hcell". iPoseProof ("Hpublish" with "Hheader Hcell") as "Hrow".
    iApply "Hfinish". by iApply (wp_client_read_row _ _ _ _ _ _ _ _ _ _ _ Hj Hhit
      with "Hreader Hlookup Hchecks Hentries Hrow").
  Qed.

  Theorem wp_wide_then_read o e links client api read reader lookup pval n R :
    val_to_Z pval i32 = Some n -> 256 ≤ n ≤ 1114111 ->
    fntbl_entry client (Examples.Text.Code.impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    data_entries (ch_data e) links (CompactData false) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData false) -∗
    (∀ u, ⌜val_to_Z u u32 = Some n⌝ -∗ WP allocate_character e u {{
      unicode_space R (fresh_wide n) }}) -∗
    WP Call (Val client) [Val pval] {{ v,
      ⌜v = val_of_loc NULL_loc⌝ ∗ R ∨
      ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗
        WP call_index reader p (i2v 0 i64) {{ r,
          ⌜val_to_Z r u32 = Some n⌝ ∗ wide_row n p }} }}.
  Proof.
    iIntros (Hv Hn) "Hctor Hapi Hchar Hkind Hdata Hreader Hlookup Hchecks Hentries Halloc".
    iApply (wp_wide_then_read_with o e links client api read reader lookup pval n R
      (λ p, WP call_index reader p (i2v 0 i64) {{ r,
        ⌜val_to_Z r u32 = Some n⌝ ∗ wide_row n p }})%I Hv Hn
      with "Hctor Hapi Hchar Hkind Hdata Hreader Hlookup Hchecks Hentries").
    iIntros (u Hu). iApply (wp_success_space with "(Halloc [//])"). by iIntros (p) "$ $".
  Qed.

  Theorem wp_ascii_then_read e links copy client api core read reader lookup
      p iv errors out saved a b tl j i c R :
    val_to_Z iv i64 = Some (character_count (a :: b :: tl)) ->
    Forall ascii_range (a :: b :: tl) -> val_to_Z j i64 = Some i ->
    at_index (a :: b :: tl) i = Some c ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    fntbl_entry reader (Examples.Text.Code.impl_client_read lookup) -∗
    fntbl_entry lookup (char_read_body read) -∗ char_checks read -∗
    char_entries read links (CompactData true) -∗
    scan_limit p (a :: b :: tl) -∗ byte_buffer p (a :: b :: tl) -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R (fresh_ascii (a :: b :: tl)) }} -∗
    WP stateful_call client p iv errors out {{ ascii_result p (a :: b :: tl) out saved R
      (λ u, WP call_index reader u j {{ r,
        ⌜val_to_Z r u32 = Some c⌝ ∗ ascii_row (a :: b :: tl) u }}) }}.
  Proof.
    iIntros (Hi Hall Hj Hhit) "Hctor Hapi Hcore Hscan Hdata Hreader Hlookup Hchecks Hentries
      Hlimit Hp Hslot Halloc".
    iApply (wp_ascii_then_read_with e links copy client api core read reader lookup
      p iv errors out saved a b tl j i c R
      (λ u, WP call_index reader u j {{ r,
        ⌜val_to_Z r u32 = Some c⌝ ∗ ascii_row (a :: b :: tl) u }})%I Hi Hall Hj Hhit
      with "Hctor Hapi Hcore Hscan Hdata Hreader Hlookup Hchecks Hentries Hlimit Hp Hslot").
    iApply (wp_success_space with "Halloc"). by iIntros (u) "$ $".
  Qed.
End Roundtrip.
