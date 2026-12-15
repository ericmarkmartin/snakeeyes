From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Errors.
From SnakeEyes.Examples.Errors Require Import Code Proof.
From SnakeEyes.CPython Require Import ExceptionCode Thread Indicator ExceptionMatch
  Subtype GivenFields GivenTuple Given.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Let view := exceptions model.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable env : given_symbols.
  Variable lib : group_symbols.
  Variable sub : subtype_symbols.

  Lemma wp_linked_given_matches client given :
    fntbl_entry client (impl_client_given_matches given) -∗
    given_entries env lib sub given -∗ given_heap view sub runtime receiver -∗
    given_matches_spec runtime receiver view client.
  Proof.
    iIntros "Hclient Hentries Hheap".
    iPoseProof (wp_PyErr_GivenExceptionMatches with "Hentries Hheap") as "#Hgiven".
    by iApply (wp_given_matches model with "Hclient Hgiven").
  Qed.

  Lemma wp_linked_matches client api helper given get current tls t :
    fntbl_entry client (impl_client_matches api) -∗
    fntbl_entry api (impl_PyErr_ExceptionMatches helper get) -∗
    fntbl_entry helper (impl__PyErr_ExceptionMatches given current) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗
    fntbl_entry current (impl__PyErr_Occurred (given_type env)) -∗
    given_entries env lib sub given -∗ given_heap view sub runtime receiver -∗
    thread_access runtime tls t -∗ indicator_access runtime exception_type t -∗
    pending_class runtime exception_type receiver view -∗
    matches_spec runtime receiver view client.
  Proof.
    iIntros "Hclient Hapi Hhelper Hget Hcurrent #Hentries Hheap Htls Haccess Hclass".
    iPoseProof (wp_PyErr_GivenExceptionMatches with "Hentries Hheap") as "#Hgiven".
    iDestruct "Hentries" as "(_ & (#Htype & _) & _)".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iPoseProof (wp__PyErr_Occurred with "Hcurrent Htype Haccess") as "#Hread".
    iPoseProof (wp_PyErr_ExceptionMatches with "Hapi Hhelper Hthread Hread Hclass Hgiven") as "#Hmatch".
    by iApply (wp_matches model with "Hclient Hmatch").
  Qed.
End Clients.
