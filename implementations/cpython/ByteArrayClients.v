From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Unary Ssize BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReleaseCode BufferCode BufferGetFrame
  BufferFillFrame BufferOwner BufferPinnedClient ByteArrayViewCode ByteArrayHeap
  ByteArrayRuntime ByteArrayAcquire ByteArrayOwner.
From SnakeEyes.Examples.BufferAccess Require Import Code Proof.

Section Clients.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable f : array_get_link.
  Variable x : Id.

  Local Notation fmt := (fill_fmt (ag_fill f)).
  Local Notation model := (array_owner_model (E:=E) d outside).
  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).
  Local Notation held := (array_held d γ κ ptr outside rest fmt x).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation auxiliary := (array_auxiliary d).
  Local Notation ticket := (pinned_ticket (export_ticket γ κ) x).
  Local Notation owner := (pinned_reference receiver x).

  Lemma wp_array_owner_get :
    array_get_code d f -∗ simple_get_api model held owner ptr id auxiliary ticket (ag_api f).
  Proof.
    iIntros "#Hcode".
    iApply (pin_simple_get model held receiver ptr id auxiliary (export_ticket γ κ) x).
    - intros h w i after Hget. iIntros "[%Hx _] _".
      destruct (array_valid_acquire d _ _ x 0 _ _ _ Hx eq_refl Hget)
        as (j & [= ->] & Howner & _). done.
    - iIntros "!>" (h p y w) "Hh Hp Hw".
      by iApply (wp_array_get_valid d γ κ ptr outside (array_keep γ rest x) f
        (λ _ _ _ _, True) (λ _ _ _ _, False) h p (i2v 0 i32) y 0 w eq_refl eq_refl
        with "Hcode Hh Hp Hw").
  Qed.

  Lemma array_export_result w out after :
    array_member d x = true -> size_during_export model x w out after ->
    out = Returned (array_length d x) ∧ after = w.
  Proof.
    intros Hx Hsize. destruct out as [n|err].
    - apply size_success in Hsize. destruct Hsize as (i & mid & Hget & -> & Hrelease).
      destruct (array_valid_acquire d _ _ x 0 _ _ _ Hx eq_refl Hget)
        as (j & [= ->] & Howner & Hcontents & ->).
      destruct Hrelease as (next & Hhook & [->|[_ []]]).
      rewrite /release_hook /array_owner_model /array_model /= Howner Hx in Hhook.
      by rewrite /registration Hcontents /= Hhook.
    - apply size_failure in Hsize.
      destruct (array_valid_acquire d _ _ x 0 _ _ _ Hx eq_refl Hsize) as (i & Hi & _).
      discriminate.
  Qed.

  (* A generated client creates its own 80-byte descriptor, observes
     the logical length, and releases the export. The caller's root
     excludes the last-owner path, so the proof needs no finalizer. *)
  Theorem wp_array_stack_size client helper release dec check dealloc h w :
    fntbl_entry client (impl_client_stack_size helper) -∗
    fntbl_entry helper (impl_client_size release (ag_api f)) -∗
    array_get_code d f -∗
    fntbl_entry release (BufferCode.impl_PyBuffer_Release dec (get_type (ag_get f))) -∗
    fntbl_entry (fn_loc (array_drop_slot d)) impl_bytearray_releasebuffer -∗
    fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    receiver h x -∗ root γ x -∗ runtime w None -∗
    WP call_ptr client h {{ v, ⌜index_value v (array_length d x)⌝ ∗
      receiver h x ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros "Hclient Hhelper #Hcode Hrelease Hslot Hdec Hcheck Hh Hroot Hw".
    iDestruct (known_array with "Hh Hw") as %(_ & Hx & _).
    iPoseProof "Hcode" as "(_ & _ & #Htype & _)".
    iPoseProof (wp_array_owner_get with "Hcode") as "Hget".
    iPoseProof (wp_array_owner_release d γ κ ptr outside rest fmt x
      with "Hrelease Htype Hslot Hdec Hcheck") as "Hdrop".
    iCombine "Hroot Hw" as "Hw".
    iEval (rewrite (keep_array_owner d γ κ ptr outside rest fmt x)) in "Hw".
    iPoseProof (wp_stack_size_simple model held owner ptr id auxiliary ticket
      client helper (ag_api f) release h x w
      with "Hclient Hhelper Hget Hdrop [Hh] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (v) "[[_ Hh] Hresult]".
    iDestruct "Hresult" as (out after [Hout Hv]) "Hw".
    destruct (array_export_result _ _ _ Hx Hout) as [-> ->].
    iSplit; first done. iFrame "Hh". by rewrite (keep_array_owner d γ κ ptr outside rest fmt x).
  Qed.
End Clients.
