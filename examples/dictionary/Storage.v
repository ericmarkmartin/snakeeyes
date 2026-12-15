From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number Dictionary Mutation Lookup DictTake
  DictStorage IdentityTable DictStorageUpdate DictStorageLookup.
From SnakeEyes.CAPI Require Import Binary Ternary Reference Dictionary Mutation.
From SnakeEyes.Examples.Dictionary Require Import Code Proof.

(* The generic contracts here are realized on logical handles by
   Iris/DictStorageLookup.v and Iris/DictStorageReference.v. A concrete
   ABI implementation must still connect handles to C addresses. *)
Section Storage.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable live : dictionary_world Id -> Id -> Prop.
  Variable address : dictionary_world Id -> Id -> loc.
  Variable target exc : Id.
  Variable common : hash_value maximum.
  Local Notation model := (dictionary_reads target exc common).
  Local Notation changes := (writes target exc common).
  Local Notation valid := (allowed target).
  Local Notation get := (dict_get_spec model runtime receiver live address).
  Local Notation strong := (dict_ref_spec model runtime receiver owned).
  Local Notation transfer := (xnewref_spec runtime owned live address).

  Lemma wp_get policy client api p q x key w :
    valid w x ->
    fntbl_entry client (match policy with
      | Checked => impl_client_dict_checked api | Suppress => impl_client_dict_get api end) -∗
    get policy api -∗ receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      ⌜borrowed live address w (value_at w x key) v⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hvalid) "Hfn Hget Hp Hq Hw".
    iPoseProof (wp_dict_get_client model runtime receiver live address policy client api
      p q x key w Hvalid with "Hfn Hget Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hlookup) "H".
    by apply (get_exact target exc common policy w x key) in Hlookup as [-> ->].
  Qed.

  Lemma wp_promote client api retain p q x key w :
    valid w x ->
    fntbl_entry client (impl_client_dict_promote api retain) -∗
    get Checked api -∗ transfer retain -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      optional_ref owned (value_at w x key) v ∗ runtime w None }}.
  Proof.
    iIntros (Hvalid) "Hfn Hget Hretain Hp Hq Hw".
    iPoseProof (wp_dict_promote_client model runtime receiver owned live address
      client api retain p q x key w Hvalid with "Hfn Hget Hretain Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hlookup) "H".
    by apply (value_exact target exc common w x key) in Hlookup as [-> ->].
  Qed.

  Lemma wp_ref client api p q slot x key w :
    valid w x ->
    fntbl_entry client (impl_client_dict_ref api) -∗ strong api -∗
    receiver p x -∗ receiver q key -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) slot {{ status, receiver p x ∗ receiver q key ∗
      ⌜val_to_Z status i32 = Some (if has_key w x key then 1 else 0)⌝ ∗
      ∃ ptr : loc, slot ↦ val_of_loc ptr ∗ optional_ref owned (value_at w x key)
        (val_of_loc ptr) ∗ runtime w None }}.
  Proof.
    iIntros (Hvalid) "Hfn Hget Hp Hq Hslot Hw".
    iPoseProof (wp_dict_ref_client model runtime receiver owned client api p q slot
      x key w Hvalid with "Hfn Hget Hp Hq Hslot Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after ptr Hlookup Hv) "[Hslot H]".
    apply (value_exact target exc common w x key) in Hlookup as [-> ->].
    iSplit; first by iPureIntro; rewrite /has_key; destruct (value_at w x key).
    iExists ptr. by iFrame.
  Qed.

  Lemma wp_extract client api remove drop p q x key w :
    valid w x ->
    fntbl_entry client (impl_client_dict_take remove api drop) -∗
    strong api -∗ delete_spec runtime receiver changes DictWrite remove -∗
    decref_spec runtime owned deferred_release drop -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      optional_ref owned (value_at w x key) v ∗ ∃ after,
        ⌜after = result_world w x key None /\ valid after x /\ value_at after x key = None⌝ ∗
        runtime after None }}.
  Proof.
    iIntros (Hvalid) "Hfn Hget Hdelete Hdrop Hp Hq Hw".
    iPoseProof (wp_take model runtime receiver owned changes deferred_release
      client api remove drop p q x key w Hvalid (valid_after_lookup target exc common w x key Hvalid)
      with "Hfn Hget Hdelete Hdrop Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Htake) "[Hr Hw]".
    have [_ Hfinal] := extracted_absent target exc common w x key out after Hvalid Htake.
    apply (extract_exact target exc common w x key) in Htake as [-> ->].
    iFrame "Hr". iExists _. by iFrame.
  Qed.
End Storage.
