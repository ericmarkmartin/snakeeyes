From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Search IterSearch MethodContains ContainsOverride.
From SnakeEyes.CAPI Require Import Binary Search.
From SnakeEyes.CPython Require Import SearchCode SearchFrame SearchApi.
From SnakeEyes.Examples.Search Require Import Code Proof Methods.

Section Clients.
  Context `{!refinedcG Σ} {W O C E : Type}.
  Variable model : search_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable targets : W -> O -> option addr.

  (* A scan can be reused under a method profile. Its proof only
     depends on the four iterator, comparison and release hooks. *)
  Lemma iter_search_with_membership has invoke op iter :
    iter_search_spec model runtime receiver op iter -∗
    iter_search_spec (with_membership model has invoke) runtime receiver op iter.
  Proof.
    iIntros "#Hiter !>" (p q x y w) "Hp Hq Hw".
    iApply (wp_wand with "(Hiter Hp Hq Hw)"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "Hresult". iExists out, after. iFrame.
    iPureIntro. by apply (iter_with_membership _ model has invoke).
  Qed.

  Definition contains_entries get : iProp Σ :=
    (fntbl_entry get SearchCode.impl_Py_TYPE ∗ contains_access model runtime receiver targets ∗
      contains_slot_spec model runtime receiver targets)%I.

  Lemma wp_linked_search op client api get iter p q seq key w :
    fntbl_entry client (search_client op api) -∗ fntbl_entry api (search_body get iter op) -∗
    (if op is Contains then contains_entries get else emp) -∗
    iter_search_spec model runtime receiver op iter -∗
    receiver p seq -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver op p q seq key w }}.
  Proof.
    iIntros "Hclient Hapi Hdeps Hiter Hp Hq Hw".
    iApply (wp_search_client with "Hclient [Hapi Hdeps Hiter] Hp Hq Hw").
    destruct op.
    - iDestruct "Hdeps" as "(Hget & Haccess & Hslot)".
      by iApply (wp_PySequence_Contains with "Hapi Hget Haccess Hslot Hiter").
    - by iApply (wp_PySequence_Count with "Hapi Hiter").
    - by iApply (wp_PySequence_Index with "Hapi Hiter").
  Qed.

  (* Python.h expands PySequence_In to PySequence_Contains. The exported
     compatibility symbol has its own separate WP in SearchApi. *)
  Lemma wp_linked_sequence_in client api get iter p q seq key w :
    fntbl_entry client (impl_client_in api) -∗
    fntbl_entry api (impl_PySequence_Contains get iter) -∗ contains_entries get -∗
    iter_search_spec model runtime receiver Contains iter -∗
    receiver p seq -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver Contains p q seq key w }}.
  Proof. exact (wp_linked_search Contains client api get iter p q seq key w). Qed.
End Clients.

Section Example.
  Context `{!refinedcG Σ}.
  Variable compare : comparison_model world nat failure.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable targets : world -> nat -> option addr.
  Local Notation model := (membership_search (max_int ssize_t) methods (profile compare)).
  Local Notation base := (fallback_search (profile compare)).

  (* The second operation uses the state left by the first. In this
     example releasing the slot's answer inserts the key being counted. *)
  Corollary wp_linked_late_count client test count get iter p q :
    identical compare 6%nat 6%nat = true ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    fntbl_entry test (impl_PySequence_Contains get iter) -∗
    fntbl_entry count (impl_PySequence_Count iter) -∗
    contains_entries model runtime receiver targets get -∗
    iter_search_spec base runtime receiver Contains iter -∗
    iter_search_spec base runtime receiver Count iter -∗
    receiver p 2%nat -∗ receiver q 6%nat -∗ runtime start None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 6%nat ∗
      ⌜val_to_Z v ssize_t = Some 1⌝ ∗ runtime finished None }}.
  Proof.
    iIntros (Hsame) "Hclient Htest Hcount (Hget & Haccess & Hslot) Hiter Hscan Hp Hq Hw".
    iApply (wp_late_count _ _ _ _ _ _ _ _ Hsame
      with "Hclient [Htest Hget Haccess Hslot Hiter] [Hcount Hscan] Hp Hq Hw").
    - iApply (wp_PySequence_Contains with "Htest Hget Haccess Hslot").
      by iApply (iter_search_with_membership with "Hiter").
    - iApply (wp_PySequence_Count with "Hcount").
      by iApply (iter_search_with_membership with "Hscan").
  Qed.
End Example.
