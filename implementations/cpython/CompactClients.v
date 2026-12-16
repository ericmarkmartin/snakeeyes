From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation.
From SnakeEyes.CAPI Require Import Unary CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeFromCode UnicodeData
  UnicodeAllocation CharWrite UnicodeChar UnicodeOrdinal CompactOrdinal
  UnicodeDecode UTF8Frame UTF8Allocation UTF8Full UTF8Clients
  ASCIIBuffer ASCIIStorage CompactASCII.
Require SnakeEyes.Examples.Text.Code SnakeEyes.Examples.Stateful.Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  (* The allocator need only expose this object's header and writable
     cell. The caller, both flag probes and the payload offset are linked. *)
  Theorem wp_client_wide_storage o e links client api v n (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some n -> 256 ≤ n ≤ 1114111 ->
    fntbl_entry client (Examples.Text.Code.impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    data_entries (ch_data e) links (CompactData false) -∗
    (∀ u, ⌜val_to_Z u u32 = Some n⌝ -∗ WP allocate_character e u {{
       unicode_space (Φ (val_of_loc NULL_loc))
         (λ p, character_storage p n (Φ (val_of_loc p))) }}) -∗
    WP Call (Val client) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hclient Hapi Hchar #Hkind Hdata Halloc".
    iApply (wp_forward_scalar i32 _ _ _ n with "Hclient"); first done.
    iApply (wp_PyUnicode_FromOrdinal _ _ _ _ _ Hv with "Hapi").
    rewrite /ordinal_route decide_True; last lia. iIntros (u Hu).
    iApply (wp_unicode_char _ _ _ _ _ Hu with "Hchar").
    rewrite /character_route decide_False; last lia.
    iApply (wp_wand with "(Halloc [//])"). iIntros (r) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (p Hp) "[Htest Hstorage]".
    iExists p. iFrame "Htest Hkind". iSplit; first done.
    by iApply (storage_character_space with "Hdata Hstorage").
  Qed.

  Theorem wp_client_ascii_storage e links copy client api core p iv errors out saved a b tl R S :
    val_to_Z iv i64 = Some (character_count (a :: b :: tl)) ->
    Forall ascii_range (a :: b :: tl) ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ scan_entries e copy p -∗
    data_entries (uw_data e) links (CompactData true) -∗
    scan_limit p (a :: b :: tl) -∗ byte_buffer p (a :: b :: tl) -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R (ascii_storage (a :: b :: tl) S) }} -∗
    WP stateful_call client p iv errors out {{ ascii_result p (a :: b :: tl) out saved R S }}.
  Proof.
    iIntros (Hi Hall) "Hclient Hapi Hcore Hscan Hdata Hlimit Hp Hcount Halloc".
    iApply (wp_client_utf8_stateful _ _ _ _ _ _ _ _ Hi with "Hclient").
    iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hapi").
    iApply (wp_utf8_scan_storage _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hall
      with "Hcore Hscan Hlimit Hp Hcount").
    iApply (wp_wand with "Halloc"). iIntros (r) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "[Htest Hstorage]".
    iExists u. iFrame "Htest". iSplit; first done.
    by iApply (ascii_storage_target with "Hdata Hstorage").
  Qed.
End Clients.
