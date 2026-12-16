From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText Memory.
From SnakeEyes.CAPI Require Import Indexed Reference Forward WideText.
From SnakeEyes.CPython Require Import SequenceCheck UnicodeNewStorage UnicodeAllocator
  WcslenModel WideCharNul FromWideWord FromWideScanFrame FromWideFrame FromWideSize FromWideEntry
  FromWideStorage FromWideNew FromWideApi.
From SnakeEyes.Examples.WideText Require Import Code.
Require SnakeEyes.Examples.WideText.Proof.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem wp_client_from_wide e links l client api p v n input w :
    val_to_Z v i64 = Some n -> input_ok input n ->
    Forall (λ c, 0 ≤ c) (default [] input) ->
    fntbl_entry client (impl_client_from_wide api) -∗
    fw_calls model runtime owned e links l WideCast api -∗ source p n input -∗ runtime w None -∗
    WP call_index client p v {{ v, source p n input ∗
      object_post runtime owned (from_wide model input n w) v }}.
  Proof.
    iIntros (Hv Hok Hfit) "Hclient Hcalls Hsrc Hw".
    iApply (wp_forward_int i64 _ _ _ _ n with "Hclient"); first done.
    by iApply (wp_PyUnicode_FromWideChar _ _ _ _ _ _ _ _ _ _ _ _ Hv Hok Hfit
      with "Hcalls Hsrc Hw").
  Qed.

  Theorem wp_client_from_wide_words e links l client api :
    fntbl_entry client (impl_client_from_wide api) -∗
    fw_calls model runtime owned e links l WideWord api -∗ from_api model runtime owned client.
  Proof.
    iIntros "Hclient Hcalls". iApply (Examples.WideText.Proof.wp_from_wide with "Hclient").
    by iApply (wp_snakeeyes_from_wide_words with "Hcalls").
  Qed.
End API.

Lemma fw_valid_cast s : valid_text s -> Forall (readable WideCast) s.
Proof.
  induction 1 as [|c rest Hc _ IH]; first done. constructor; last done.
  destruct Hc. split; last done. change (-2147483648 ≤ c ≤ 2147483647). lia.
Qed.

Section Regular.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S : iProp Σ).

  Definition fw_alloc_result new refs flags R S s v :=
    (⌜v = val_of_loc NULL_loc⌝ ∗ R ∗ new_state new refs flags ∨
      ∃ u, ⌜v = val_of_loc u⌝ ∗ fw_live_row token new refs flags S s u)%I.

  Definition fw_regular_entries e links l client api s :=
    (fntbl_entry client (impl_client_from_wide api) ∗ fntbl_entry api (fw_export e WideCast) ∗
      fntbl_entry (fw_max e) (fw_scanner e WideCast) ∗ fntbl_entry (fw_size e) wcslen_body ∗
      fw_writer e links l s)%I.

  (* Directly construct a known valid object, bypassing the abstract
     cache, error services and publication relation. On failure the
     original source and type count are still available. *)
  Theorem wp_client_from_regular new h N rt tbl refs flags e links l client api p v n s R S :
    val_to_Z v i64 = Some n -> input_ok (Some s) n ->
    fw_regular s -> valid_text s -> feature flags (1 ≪ 28) = true ->
    fw_regular_entries e links l client api s -∗
    new_services token new h (fw_new e) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗ source p n (Some s) -∗
    WP call_index client p v {{ v, source p n (Some s) ∗ fw_alloc_result new refs flags R S s v }}.
  Proof.
    iIntros (Hv Hok Hreg Hvalid Hflags)
      "(Hclient & Hapi & Hscan & Hstrlen & Hwrite) Hnew Hstate Hpaths Hsrc".
    iAssert (⌜has_layout_loc p (it_layout i32)⌝)%I as %Hp.
    { by iDestruct "Hsrc" as "[[_ [$ _]] _]". }
    iPoseProof (wcslen_model with "Hstrlen") as "Hsize".
    iPoseProof (fw_new_supply _ _ _ _ _ _ _ _ _ _ _ _ Hreg Hvalid Hflags
      with "Hnew Hstate Hpaths") as "Halloc".
    iApply (wp_forward_int i64 _ _ _ _ n with "Hclient"); first done.
    iApply (wp_from_entry _ _ _ _ _ _ (Some s) _ Hv Hok (fw_valid_cast _ Hvalid)
      with "Hapi Hscan Hsize Hsrc").
    destruct s as [|c rest]; first done.
    rewrite /fw_input /fw_request. unfold fw_regular in Hreg.
    rewrite Hreg (proj2 (wide_no_bad _) Hvalid).
    iApply (fw_build_from _ _ _ _ _ (c :: rest) _ _ _ Hreg Hvalid Hp with "Hwrite Halloc [] []").
    - iIntros "Hfail". iLeft. by iFrame.
    - iIntros (u) "Hrow". iRight. iExists u. by iFrame.
  Qed.
End Regular.
