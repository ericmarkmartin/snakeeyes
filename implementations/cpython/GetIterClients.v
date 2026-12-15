From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration IteratorObjects IteratorDispatch
  MethodIteration IteratorCleanup.
From SnakeEyes.CAPI Require Import Unary Reference Iteration.
From SnakeEyes.CPython Require Import GetIterFrame GetIter.
From SnakeEyes.Examples.Iteration Require Import Code Proof Cleanup.

Section Clients.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : iteration_protocol W O S E.
  Variable code : S -> addr.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned cursor_ref : loc -> O -> iProp Σ.
  Variable e : getiter_symbols.

  Lemma wp_linked_getiter k client api p x w :
    fntbl_entry client (match k with Synchronous => impl_client_get_iter api
                                 | Asynchronous => impl_client_get_aiter api end) -∗
    fntbl_entry api (getiter_body e k) -∗
    getiter_entries m code runtime receiver owned cursor_ref e k -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ get_iter_post runtime receiver cursor_ref
        (features (iterator_objects m)) (iteration_slot m) (iterator_route m) k p x w }}.
  Proof.
    iIntros "Hclient Hapi Hentries Hp Hw".
    iApply (wp_get_iter_client with "Hclient [Hapi Hentries] Hp Hw").
    by iApply (wp_getiter_body with "Hapi Hentries").
  Qed.
End Clients.

Section Cleanup.
  Context `{!refinedcG Σ}.
  Variable code : iteration_handler unit -> addr.
  Variable runtime : cleanup_world -> option cursor_error -> iProp Σ.
  Variable receiver owned cursor_ref : loc -> nat -> iProp Σ.
  Variable e : getiter_symbols.
  Local Notation deps := (getiter_entries cleanup_iterator code runtime receiver owned cursor_ref e).

  (* Dropping invalid result 6 replaces __iter__ while the error is
     pending. Once handled, acquisition can return receiver 2 itself. *)
  Corollary wp_cpython_invalid_iteration client api p :
    fntbl_entry client (impl_client_get_iter api) -∗
    fntbl_entry api (getiter_body e Synchronous) -∗ deps Synchronous -∗
    receiver p 2%nat -∗ runtime cleanup_start None -∗
    WP call_ptr client p {{ v, receiver p 2%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime cleanup_error (Some BadIterator) }}.
  Proof.
    iIntros "Hclient Hapi Hentries Hp Hw".
    iApply (wp_invalid_iteration runtime receiver cursor_ref with "Hclient [Hapi Hentries] Hp Hw").
    by iApply (wp_PyObject_GetIter with "Hapi Hentries").
  Qed.

  Corollary wp_cpython_updated_iteration client api p :
    fntbl_entry client (impl_client_get_iter api) -∗
    fntbl_entry api (getiter_body e Synchronous) -∗ deps Synchronous -∗
    receiver p 2%nat -∗ runtime cleanup_error None -∗
    WP call_ptr client p {{ v, receiver p 2%nat ∗ optional_ref cursor_ref (Some 2%nat) v ∗
      runtime cleanup_retry None }}.
  Proof.
    iIntros "Hclient Hapi Hentries Hp Hw".
    iApply (wp_updated_iteration with "Hclient [Hapi Hentries] Hp Hw").
    by iApply (wp_PyObject_GetIter with "Hapi Hentries").
  Qed.
End Cleanup.
