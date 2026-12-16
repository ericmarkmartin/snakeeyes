From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import Indexed StringBuffers WideText.
From SnakeEyes.CPython Require Import SequenceCheck Increment UnicodeData UnicodeUnit UnicodeAllocator
  UnicodeNewStorage FromWideScanFrame FromWideClients UTF8ViewApi UTF8ViewFrame
  UTF8FillRows Latin1Bytes Latin1Clients Latin1Row Latin1Roundtrip Latin1Size Latin1SizedClients.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S T Err : iProp Σ).

  (* The private bytes object, if needed, is released on every
     return from the first UTF-8 call. Its release continuation U
     is preserved by the second call and returned with the cache. *)
  Theorem wp_wide_to_latin_utf8_sized new h N rt tbl refs flags fw links l
      ve e w decode from encode api p v n data slot old R S T Err (U : iProp Σ) :
    val_to_Z v i64 = Some n -> input_ok (Some (latin_text data)) n ->
    (2 ≤ length data)%nat -> Z.of_nat (length data) ≤ latin_limit ->
    contains_latin data -> feature flags (1 ≪ 28) = true ->
    fw_regular_entries fw links l decode from (latin_text data) -∗
    new_services token new h (fw_new fw) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗
    fntbl_entry encode (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    (S -∗ T ∗ latin_sized_services token ve e w links (CompactData false) data Err U) -∗
    source p n (Some (latin_text data)) -∗ size_out slot old None -∗
    WP call_index decode p v {{ v, source p n (Some (latin_text data)) ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∗ size_out slot old None ∨
       ∃ u, ⌜v = val_of_loc u⌝ ∗ T ∗ new_state new (incremented refs) flags ∗
         latin_receipt token new u (Z.of_nat (length data)) ∗
         latin_sized_followup token u (CompactData false) 1 data Err U encode slot old) }}.
  Proof.
    iIntros (Hv Hok Hreg Hsize Hlatin Hflags)
      "Hdecode Hnew Hstate Hpaths Hencode Hapi Hnext Hsrc Hslot".
    iApply (wp_wide_latin_then token _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hv Hok Hreg Hlatin Hflags with "Hdecode Hnew Hstate Hpaths [Hencode Hapi Hnext] Hsrc Hslot").
    iIntros (u) "HS Htype Hcold Hlatin Hslot".
    iDestruct ("Hnext" with "HS") as "[$ Hservices]".
    by iApply (wp_client_latin_sized_repeat token ve e w links u (CompactData false)
      1 data Err U encode api slot old ltac:(done) Hsize
      with "Hencode Hapi Hservices Htype Hcold Hlatin Hslot").
  Qed.
End Roundtrip.
