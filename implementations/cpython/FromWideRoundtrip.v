From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import Indexed WideText.
From SnakeEyes.CPython Require Import SequenceCheck Increment UnicodeAllocator UnicodeNewStorage
  WideCharCode WideCharFrame WideCharCall WideCharCheck WideCharWorker WideCharKnown
  FromWideScanFrame FromWideEntry FromWideClass FromWideStorage FromWideNew FromWideClients
  FromWideExport.
From SnakeEyes.Examples.WideText Require Import Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition fw_query_copy t links encode u s dst old :=
    (WP wide_transfer encode u NULL_loc (i2v (-1) i64) {{ size,
      ⌜val_to_Z size i64 = Some (character_count s + 1)%Z⌝ ∗
      WP wide_transfer encode u dst size {{ r, ⌜val_to_Z r i64 = Some (character_count s)⌝ ∗
        wchar_object t links u (fw_path s) (fw_width s) s ∗
        target Wide dst (character_count s + 1) (Some old) (terminated s) }} }})%I.

  (* Use the unmodified signed-input bodies, the actual successful
     PyUnicode_New record and two calls via a second generated client.
     Counted embedded zeros and lone surrogates are preserved. *)
  Theorem wp_from_wide_roundtrip new h N rt tbl refs flags e links l t
      decode from encode into p v n s dst old R S :
    val_to_Z v i64 = Some n -> input_ok (Some s) n ->
    fw_regular s -> valid_text s -> feature flags (1 ≪ 28) = true ->
    fw_regular_entries e links l decode from s -∗
    fntbl_entry encode (impl_client_wide into) -∗
    fntbl_entry into (wchar_export t false) -∗ wa_checks t -∗
    fntbl_entry (wc_length t) impl_unicode_get_widechar_size -∗
    wc_entries t links (fw_path s) (fw_width s) -∗
    new_services token new h (fw_new e) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗ source p n (Some s) -∗
    target Wide dst (character_count s + 1) (Some old) [] -∗
    WP call_index decode p v {{ v, source p n (Some s) ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∗
         target Wide dst (character_count s + 1) (Some old) [] ∨
       ∃ u, ⌜v = val_of_loc u⌝ ∗ S ∗ new_state new (incremented refs) flags ∗
         fw_receipt token new u s ∗ fw_query_copy t links encode u s dst old) }}.
  Proof.
    iIntros (Hv Hok Hreg Hvalid Hflags)
      "Hdecode Hencode Hinto Hchecks Hlen Hentries Hnew Hstate Hpaths Hsrc Hdst".
    iPoseProof (wp_client_from_regular _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hv Hok Hreg Hvalid Hflags with "Hdecode Hnew Hstate Hpaths Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ [Hfail|Hok]]".
    - iLeft. iDestruct "Hfail" as "(-> & HR & Hstate)". by iFrame.
    - iRight. iDestruct "Hok" as (u ->) "((HS & Hstate & Hreceipt) & Hrow)".
      iDestruct (fw_export_row _ _ _ _ _ _ Hreg Hvalid with "Hlen Hentries Hreceipt Hrow")
        as "[Hreceipt Hwchar]".
      iExists u. iFrame "HS Hstate Hreceipt". iSplit; first done.
      iApply (wp_client_wide_query_copy t links encode into u (fw_path s) (fw_width s)
        s dst (i2v (-1) i64) (-1) old ltac:(done)
        with "Hencode Hinto Hchecks Hwchar Hdst").
  Qed.
End Roundtrip.
