From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Search IterSearch MethodContains ContainsOverride.
From SnakeEyes.CAPI Require Import Binary Search.
From SnakeEyes.CPython Require Import SearchCode SearchFrame SearchApi SearchClients
  IterSearchFrame IterSearchApi.
From SnakeEyes.Examples.Search Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.
  Variable targets : W -> O -> option addr.
  Variable has : W -> O -> bool.
  Variable invoke : O -> O -> effect W bool E.
  Local Notation model := (with_membership (iterator_search protocol) has invoke).

  Theorem wp_scanned_client mode op client api get iter p q seq key w :
    search_supported mode op ->
    fntbl_entry client (search_client op api) -∗ fntbl_entry api (search_body get iter op) -∗
    (if op is Contains then contains_entries model runtime receiver targets get else emp) -∗
    fntbl_entry iter (scan_body env mode) -∗
    iter_search_entries protocol runtime receiver cursor owned class env -∗
    receiver p seq -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver op p q seq key w }}.
  Proof.
    iIntros (Hs) "Hclient Hapi Hdeps Hiter Hentries Hp Hq Hw".
    iApply (wp_linked_search model runtime receiver targets op client api get iter
      with "Hclient Hapi Hdeps [Hiter Hentries] Hp Hq Hw").
    iApply iter_search_with_membership.
    by iApply (wp_iter_search_body with "Hiter Hentries").
  Qed.
End Client.

Section Example.
  Context `{!refinedcG Σ}.
  Variable compare : comparison_model world nat failure.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver cursor owned : loc -> nat -> iProp Σ.
  Variable class : world -> failure -> loc.
  Variable env : scan_symbols.
  Variable targets : world -> nat -> option addr.
  Local Notation model := (membership_search (max_int ssize_t) methods (profile compare)).

  (* The first call invokes the membership slot. The second really
     takes the loop, compares and drops item 6, observes exhaustion
     after StopIteration was cleared, then drops cursor 7. *)
  Corollary wp_scanned_late_count client test count get iter p q :
    identical compare 6%nat 6%nat = true ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    fntbl_entry test (impl_PySequence_Contains get iter) -∗
    fntbl_entry count (impl_PySequence_Count iter) -∗
    contains_entries model runtime receiver targets get -∗
    fntbl_entry iter (scan_body env SignedIncrement) -∗
    iter_search_entries (iteration compare) runtime receiver cursor owned class env -∗
    receiver p 2%nat -∗ receiver q 6%nat -∗ runtime start None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 6%nat ∗
      ⌜val_to_Z v ssize_t = Some 1⌝ ∗ runtime finished None }}.
  Proof.
    iIntros (Hsame) "Hclient Htest Hcount Hdeps #Hiter #Hentries Hp Hq Hw".
    iApply (wp_linked_late_count _ _ _ _ _ _ _ _ _ _ _ Hsame
      with "Hclient Htest Hcount Hdeps [] [] Hp Hq Hw").
    - by iApply (wp__PySequence_IterSearch with "Hiter Hentries").
    - by iApply (wp__PySequence_IterSearch with "Hiter Hentries").
  Qed.
End Example.
