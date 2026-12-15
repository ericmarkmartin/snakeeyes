From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration IteratorObjects
  IteratorDispatch IteratorCleanup.
From SnakeEyes.Iris Require Import Iteration.
From SnakeEyes.CAPI Require Import Unary Reference Iteration.
From SnakeEyes.Examples.Iteration Require Import Code Proof.

Section Cleanup.
  Context `{!refinedcG Σ}.
  Variable runtime : cleanup_world -> option cursor_error -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Local Notation has := (features cleanup_objects).
  Local Notation invoke := (iterator_route cleanup_iterator).
  Local Notation get_spec := (get_iter_spec runtime receiver owned_ref has
    cleanup_slot invoke Synchronous).

  Lemma wp_invalid_iteration client api p :
    fntbl_entry client (impl_client_get_iter api) -∗ get_spec api -∗
    receiver p 2%nat -∗ runtime cleanup_start None -∗
    WP call_ptr client p {{ v, receiver p 2%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime cleanup_error (Some BadIterator) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_get_iter_client runtime receiver owned_ref has cleanup_slot invoke
      Synchronous client api p 2%nat cleanup_start with "Hfn Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "[Hp H]". iDestruct "H" as (out after Hrun) "Hpost".
    apply cleanup_first in Hrun as [-> ->]. by iFrame.
  Qed.

  (* The caller must have dealt with the first exception before retrying
     in the resulting world. The retry uses a new method on the class. *)
  Lemma wp_updated_iteration client api p :
    fntbl_entry client (impl_client_get_iter api) -∗ get_spec api -∗
    receiver p 2%nat -∗ runtime cleanup_error None -∗
    WP call_ptr client p {{ v, receiver p 2%nat ∗ optional_ref owned_ref (Some 2%nat) v ∗
      runtime cleanup_retry None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_get_iter_client runtime receiver owned_ref has cleanup_slot invoke
      Synchronous client api p 2%nat cleanup_error with "Hfn Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "[Hp H]". iDestruct "H" as (out after Hrun) "Hpost".
    apply cleanup_second in Hrun as [-> ->]. by iFrame.
  Qed.

  Lemma wp_exhausted_iteration client api p :
    fntbl_entry client (impl_client_next api) -∗
    next_spec runtime receiver owned_ref has cleanup_advance cursor_stops cleanup_dismiss api -∗
    receiver p 2%nat -∗ runtime cleanup_retry None -∗
    WP call_ptr client p {{ v, receiver p 2%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime cleanup_complete None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_next_client runtime receiver owned_ref has cleanup_advance cursor_stops
      cleanup_dismiss client api p 2%nat cleanup_retry (eq_refl _)
      with "Hfn Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (item err after Hrun) "[Href Hw]".
    destruct (next_raised_effect cleanup_advance cursor_stops cleanup_dismiss
      2%nat cleanup_retry CursorStop stop_pending item err after
      (λ out mid, proj1 (cleanup_step out mid)) Hrun) as [-> Hafter].
    destruct Hafter as [-> ->]. by iFrame.
  Qed.
End Cleanup.
