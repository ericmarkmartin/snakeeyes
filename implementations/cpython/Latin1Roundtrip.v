From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import Indexed StringBuffers WideText.
From SnakeEyes.CPython Require Import SequenceCheck Increment UnicodeData UnicodeUnit UnicodeAllocator
  UnicodeNewStorage FromWideScanFrame FromWideClients UTF8ViewApi UTF8ViewFrame
  UTF8FillRows Latin1Bytes Latin1Clients Latin1Row.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S T Err : iProp Σ).

  (* A non-ASCII code point selects CompactLatin. At least two
     characters bypass the singleton cache. The second client reads
     from the actual object filled by the first, including its empty
     cache slot. It can populate that cache and read it back. *)
  Lemma wp_wide_latin_then new h N rt tbl refs flags fw links l
      decode from p v n data slot old R S T (next : loc -> iProp Σ) :
    val_to_Z v i64 = Some n -> input_ok (Some (latin_text data)) n ->
    (2 ≤ length data)%nat -> contains_latin data -> feature flags (1 ≪ 28) = true ->
    fw_regular_entries fw links l decode from (latin_text data) -∗
    new_services token new h (fw_new fw) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗
    (∀ u, S -∗ view_receiver u true -∗
      cache_record u (CompactData false) ByteWidth (Z.of_nat (length data)) NULL_loc 0 -∗
      latin_source u (CompactData false) 1 data -∗ size_out slot old None -∗ T ∗ next u) -∗
    source p n (Some (latin_text data)) -∗ size_out slot old None -∗
    WP call_index decode p v {{ v, source p n (Some (latin_text data)) ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∗ size_out slot old None ∨
       ∃ u, ⌜v = val_of_loc u⌝ ∗ T ∗ new_state new (incremented refs) flags ∗
         latin_receipt token new u (Z.of_nat (length data)) ∗
         next u) }}.
  Proof.
    iIntros (Hv Hok Hreg Hlatin Hflags)
      "Hdecode Hnew Hstate Hpaths Hnext Hsrc Hslot".
    iPoseProof (wp_client_from_regular _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hv Hok (latin_regular data Hreg) (latin_valid data) Hflags
      with "Hdecode Hnew Hstate Hpaths Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ [Hfail|Hok]]".
    - iLeft. iDestruct "Hfail" as "(-> & HR & Hstate)". by iFrame.
    - iRight. iDestruct "Hok" as (u ->) "((HS & Hstate & Hreceipt) & Hrow)".
      iDestruct (from_wide_latin_row _ _ _ _ Hlatin with "Hreceipt Hrow")
        as "(Hreceipt & Htype & Hcold & Hlatin)".
      iExists u. iFrame "Hstate Hreceipt". iSplit; first done.
      by iApply ("Hnext" with "HS Htype Hcold Hlatin Hslot").
  Qed.

  Theorem wp_wide_to_latin_utf8 new h N rt tbl refs flags fw links l
      ve e w decode from encode api p v n data slot old R S T Err :
    val_to_Z v i64 = Some n -> input_ok (Some (latin_text data)) n ->
    (2 ≤ length data ≤ 256)%nat -> contains_latin data -> feature flags (1 ≪ 28) = true ->
    fw_regular_entries fw links l decode from (latin_text data) -∗
    new_services token new h (fw_new fw) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗
    fntbl_entry encode (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    (S -∗ T ∗ latin_services token ve e w links (CompactData false) Err) -∗
    source p n (Some (latin_text data)) -∗ size_out slot old None -∗
    WP call_index decode p v {{ v, source p n (Some (latin_text data)) ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∗ size_out slot old None ∨
       ∃ u, ⌜v = val_of_loc u⌝ ∗ T ∗ new_state new (incremented refs) flags ∗
         latin_receipt token new u (Z.of_nat (length data)) ∗
         latin_followup token u (CompactData false) 1 data Err encode slot old) }}.
  Proof.
    iIntros (Hv Hok [Hreg Hsmall] Hlatin Hflags)
      "Hdecode Hnew Hstate Hpaths Hencode Hapi Hnext Hsrc Hslot".
    iApply (wp_wide_latin_then _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hv Hok Hreg Hlatin Hflags with "Hdecode Hnew Hstate Hpaths [Hencode Hapi Hnext] Hsrc Hslot").
    iIntros (u) "HS Htype Hcold Hlatin Hslot".
    iDestruct ("Hnext" with "HS") as "[$ Hservices]".
    by iApply (wp_client_latin_repeat token ve e w links u (CompactData false)
      1 data Err encode api slot old ltac:(done) Hsmall
      with "Hencode Hapi Hservices Htype Hcold Hlatin Hslot").
  Qed.
End Roundtrip.
