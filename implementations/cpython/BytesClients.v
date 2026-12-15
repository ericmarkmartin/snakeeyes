From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Unary Ssize BufferAccess.
From SnakeEyes.CPython Require Import ReleaseCode ReleaseCounts BufferCode
  BufferGetFrame BufferFillFrame BytesHeap BytesSimple BytesOwner.
From SnakeEyes.Examples.BufferAccess Require Import Code Proof.

Section Clients.
  Context {E : Type}
    `{Countable Id, Countable T, !Infinite T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable f : bytes_get_link.
  Variable x : Id.

  Local Notation fmt := (fill_fmt (bytes_fill_env f)).
  Local Notation model := (owner_model (T:=T) (E:=E) d outside).
  Local Notation runtime := (bytes_runtime (T:=T) d γ κ ptr outside rest fmt).
  Local Notation held := (owner_runtime (T:=T) d γ κ ptr outside rest fmt x).
  Local Notation receiver := (bytes_receiver d γ ptr).
  Local Notation auxiliary := (bytes_auxiliary (T:=T) d).
  Local Notation start := (bytes_start ptr).
  Local Notation ticket := (owner_ticket γ κ x).

  Definition owner_receiver h y : iProp Σ := (⌜y = x⌝ ∗ receiver h y)%I.

  Lemma wp_bytes_owner_get :
    bytes_get_code d f -∗ simple_get_api model held owner_receiver ptr start auxiliary ticket (bytes_get f).
  Proof.
    iIntros "#Hcode !>" (h p y w) "[-> Hh] Hp Hw".
    iDestruct (known_bytes with "Hh Hw") as %(_ & Hx & _).
    iPoseProof (wp_bytes_simple_get d γ κ ptr outside (keep_owner γ rest x) f
      (λ _ _ _ _, True) (λ _ _ _ _, False) with "Hcode") as "#Hget".
    iApply (wp_wand with "(Hget Hh Hp Hw)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out Hv) "[Hh Hpost]".
    iDestruct "Hpost" as (after Hacquire) "[Hw Hview]".
    destruct (bytes_simple _ _ _ _ _ _ _ Hx Hacquire) as (i & -> & Howner & _).
    iDestruct "Hview" as "[Hfields Hticket]".
    iExists (Returned i). iSplit; first done. iSplitL "Hh"; first by iFrame.
    iExists after. by iFrame.
  Qed.

  Lemma bytes_export_result w out after :
    is_bytes d x = true -> size_during_export model x w out after ->
    out = Returned (bytes_count d x) ∧ after = w.
  Proof.
    intros Hx Hsize. destruct out as [n|e].
    - apply size_success in Hsize. destruct Hsize as (i & mid & Hget & -> & Hrelease).
      destruct (bytes_simple _ _ _ _ _ _ _ Hx Hget) as (j & [= ->] & _ & Hcontents & ->).
      destruct Hrelease as (next & -> & [->|[_ []]]).
      by rewrite /registration Hcontents.
    - apply size_failure in Hsize.
      destruct (bytes_simple _ _ _ _ _ _ _ Hx Hsize) as (i & Hi & _). discriminate.
  Qed.

  (* All reachable code is supplied by translated bodies. The caller
     keeps a reference, so the deallocator entry is unnecessary. *)
  Theorem wp_bytes_stack_size client helper release dec check dealloc h w :
    fntbl_entry client (impl_client_stack_size helper) -∗
    fntbl_entry helper (impl_client_size release (bytes_get f)) -∗
    bytes_get_code d f -∗
    fntbl_entry release (BufferCode.impl_PyBuffer_Release dec (get_type (bytes_get_env f))) -∗
    fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    receiver h x -∗ root γ x -∗ runtime w None -∗
    WP call_ptr client h {{ v, ⌜index_value v (bytes_count d x)⌝ ∗
      receiver h x ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros "Hclient Hhelper #Hcode Hrelease Hdec Hcheck Hh Hroot Hw".
    iDestruct (known_bytes with "Hh Hw") as %(_ & Hx & _).
    iPoseProof "Hcode" as "(_ & #Htype & _)".
    iPoseProof (wp_bytes_owner_get with "Hcode") as "Hget".
    iPoseProof (wp_bytes_owner_release d γ κ ptr outside rest fmt x
      with "Hrelease Htype Hdec Hcheck") as "Hdrop".
    iCombine "Hroot Hw" as "Hw". iEval (rewrite (keep_reference d γ κ ptr outside rest fmt x)) in "Hw".
    iPoseProof (wp_stack_size_simple model held owner_receiver ptr start auxiliary ticket
      client helper (bytes_get f) release h x w
      with "Hclient Hhelper Hget Hdrop [Hh] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (v) "[[_ Hh] Hresult]".
    iDestruct "Hresult" as (out after [Hout Hv]) "Hw".
    destruct (bytes_export_result _ _ _ Hx Hout) as [-> ->].
    iSplit; first done. iFrame "Hh". by rewrite (keep_reference d γ κ ptr outside rest fmt x).
  Qed.
End Clients.
