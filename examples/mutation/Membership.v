From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number Mutation DictStorage IdentityTable
  DictStorageUpdate DictStorageLookup.
From SnakeEyes.CAPI Require Import Binary Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Storage.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable target exc : Id.
  Variable common : hash_value maximum.
  Local Notation model := (tables target exc common).

  Lemma wp_contains client api p q x key w :
    allowed target w x ->
    fntbl_entry client (impl_client_dict_contains api) -∗
    key_spec runtime receiver model (ContainsKey Dictionary) api -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      int_result runtime bool_code (Returned (has_key w x key)) w v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_key_client runtime receiver model (ContainsKey Dictionary) client api
      p q x key w Hvalid with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hread) "Hv".
    by apply (contains_at target exc common w x key) in Hread as [-> ->].
  Qed.
End Storage.
