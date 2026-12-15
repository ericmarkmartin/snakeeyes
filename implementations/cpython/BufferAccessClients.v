From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Binary Ssize BufferAccess.
From SnakeEyes.CPython Require Import BufferCode BufferGetFrame BufferGet BufferRelease.
From SnakeEyes.Examples.BufferAccess Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable locate : K -> addr.

  Local Notation acquire_at := (acquire_api m runtime receiver address start auxiliary ticket).
  Local Notation release_at := (release_api m runtime address start auxiliary ticket).
  Local Notation get_deps := (get_dependencies m runtime receiver address start auxiliary ticket locate).
  Local Notation release_deps := (release_dependencies m runtime owned address start auxiliary ticket locate).

  Lemma wp_acquire_client client api env :
    fntbl_entry client (impl_client_acquire api) -∗ fntbl_entry api (get_body env) -∗
    get_deps env -∗ acquire_at client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_acquire with "Hclient").
    by iApply (wp_PyObject_GetBuffer with "Hapi Hdeps").
  Qed.

  Lemma wp_release_client client api dec ty :
    fntbl_entry client (impl_client_release api) -∗
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗ release_deps dec ty -∗ release_at client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_release with "Hclient").
    by iApply (wp_PyBuffer_Release with "Hapi Hdeps").
  Qed.

  (* The public routines load the get slot from the argument, then
     independently select the release slot from the returned owner. *)
  Theorem wp_buffer_stack_size client helper get release env dec ty h x w :
    fntbl_entry client (impl_client_stack_size helper) -∗
    fntbl_entry helper (impl_client_size release get) -∗
    fntbl_entry get (get_body env) -∗ get_deps env -∗
    fntbl_entry release (impl_PyBuffer_Release dec ty) -∗ release_deps dec ty -∗
    receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ ∃ out after,
      ⌜size_during_export m x w out after ∧ index_value v (encode_result id (-1) out).1⌝ ∗
      runtime after (pending_error out) }}.
  Proof.
    iIntros "Hclient Hhelper Hget Hgetdeps Hrelease Hreleasedeps Hh Hw".
    iPoseProof (wp_PyObject_GetBuffer with "Hget Hgetdeps") as "Hacquire".
    iPoseProof (wp_PyBuffer_Release with "Hrelease Hreleasedeps") as "Hdrop".
    by iApply (wp_stack_size with "Hclient Hhelper Hacquire Hdrop Hh Hw").
  Qed.

  Corollary wp_buffer_known_size client get release env dec ty h p x w base n ro :
    (∀ out mid, acquire m x 0 w out mid ->
      ∃ i, out = Returned i ∧ contents i = byte_buffer base n ro 0) ->
    fntbl_entry client (impl_client_size release get) -∗
    fntbl_entry get (get_body env) -∗ get_deps env -∗
    fntbl_entry release (impl_PyBuffer_Release dec ty) -∗ release_deps dec ty -∗
    receiver h x -∗ view_space p -∗ runtime w None -∗
    WP call_pair client h p {{ v,
      ⌜index_value v n⌝ ∗ receiver h x ∗ cleared_view p ∗
      ∃ after, ⌜size_during_export m x w (Returned n) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hknown) "Hclient Hget Hgetdeps Hrelease Hreleasedeps Hh Hp Hw".
    iPoseProof (wp_PyObject_GetBuffer with "Hget Hgetdeps") as "Hacquire".
    iPoseProof (wp_PyBuffer_Release with "Hrelease Hreleasedeps") as "Hdrop".
    by iApply (wp_known_size m runtime receiver address start auxiliary ticket
      client get release h p x w base n ro Hknown
      with "Hclient Hacquire Hdrop Hh Hp Hw").
  Qed.
End Clients.
