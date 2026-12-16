From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode ReleaseCounts
  BufferCode BufferRelease BufferOwner ByteArrayViewCode ByteArrayHeap ByteArrayRuntime
  ByteArrayRelease.

Section Owner.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.
  Variable x : Id.

  Definition array_keep w err := (root γ x ∗ rest w err)%I.
  Definition array_held := array_runtime d γ κ ptr outside array_keep fmt.
  Definition array_owner_model : access_model (object_heap Id) Id loc unit loc E :=
    array_model d (λ _ _ _ _, True) (released outside (λ _ _ _ _, False)).

  Local Notation ticket := (export_ticket γ κ).
  Local Notation auxiliary := (array_auxiliary d).
  Local Notation held_ticket := (pinned_ticket ticket x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation locate := (λ _ : unit, array_drop_slot d).
  Local Notation state := (array_store d κ ptr array_keep fmt).

  Lemma keep_array_owner w err :
    root γ x ∗ array_runtime d γ κ ptr outside rest fmt w err ⊣⊢ array_held w err.
  Proof.
    iSplit.
    - iIntros "[Hroot Hw]". iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
      iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hfmt & Hrest)".
      iExists roots. iFrame "Hstore Hlow Hhigh". iExists table. by iFrame.
    - iIntros "Hw". iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
      iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hfmt & Hroot & Hrest)".
      iFrame "Hroot". iExists roots. iFrame "Hstore Hlow Hhigh". iExists table. by iFrame.
  Qed.

  Theorem wp_array_owner_release api dec ty check dealloc :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    fntbl_entry ty BufferCode.impl_Py_TYPE -∗
    fntbl_entry (fn_loc (array_drop_slot d)) impl_bytearray_releasebuffer -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    release_api array_owner_model array_held ptr id auxiliary held_ticket api.
  Proof.
    iIntros "Hapi Htype Hslot Hdec Hcheck".
    iApply (wp_PyBuffer_Release _ _ (pinned_reference owned x) _ _ _ _ locate with "Hapi").
    iFrame "Htype". iSplitR.
    { iApply pin_methods. iApply array_release_methods. }
    iSplitR.
    { iIntros "!>" (p i w err Hnone [Hx _]). cbn [array_owner_model array_model release_slot] in Hnone.
      rewrite Hx in Hnone. discriminate. }
    iSplitL "Hslot".
    { iApply pin_calls. by iApply (array_release_calls with "Hslot"). }
    iApply (drop_pinned_owner array_owner_model γ ptr outside state x _ _ _ eq_refl
      with "Hdec Hcheck").
    intros w err. by iIntros "(%table & _ & _ & _ & _ & _ & $ & _)".
  Qed.
End Owner.
