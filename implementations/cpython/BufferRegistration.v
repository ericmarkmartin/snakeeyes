From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership BufferExports.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode Release ReleaseCounts
  BufferCode BufferStorage BufferRelease.

Section Registration.
  Context {B K E : Type}
    `{Countable Id, Countable T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id B)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable m : access_model (object_heap Id) Id B K T E.
  Variable auxiliary : loc -> issued T Id B -> iProp Σ.

  Definition registered_state h err : iProp Σ :=
    ((∃ table : gmap T (export_view Id B), export_table κ table) ∗ rest h err)%I.

  Definition registered_runtime := release_runtime γ ptr outside registered_state.

  Local Notation ticket := (export_ticket γ κ).
  Local Notation owned := (counted_owned γ ptr).

  (* Retiring an export transfers the root to the caller without
     changing either the physical count or the multiset of roots. *)
  Lemma registered_retirement :
    (□ ∀ p i, auxiliary p i -∗ view_suffix p) -∗
    retire_without_hook m registered_runtime owned ptr auxiliary ticket.
  Proof.
    iIntros "#Hsuffix !>" (p i h err _) "Haux Hticket Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htable & Hrest)".
    iDestruct "Htable" as (table) "Htable".
    iMod (retire_export with "Htable Hticket") as "[Htable Hroot]".
    iModIntro. iSplitL "Haux"; first by iApply ("Hsuffix" with "Haux").
    iSplitL "Hroot"; first by iFrame.
    iExists roots. iFrame "Hstore Hcounts Hupper Hrest". iExists _. done.
  Qed.

  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.
  Variable start : B -> loc.
  Variable locate : K -> addr.

  Theorem wp_registered_release api dec ty check dealloc :
    release_owner m = released outside finalize ->
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗ fntbl_entry ty impl_Py_TYPE -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside registered_state finalize dealloc -∗
    (□ ∀ p i, auxiliary p i -∗ view_suffix p) -∗
    release_methods m registered_runtime ptr start auxiliary ticket locate -∗
    release_calls m registered_runtime owned ptr start auxiliary ticket locate -∗
    release_api m registered_runtime ptr start auxiliary ticket api.
  Proof.
    iIntros (Hrelease) "Hapi Htype Hdec Hcheck Hlast Hsuffix Hmethods Hcalls".
    iApply (wp_PyBuffer_Release _ _ owned _ _ _ _ locate with "Hapi").
    iFrame "Htype Hmethods Hcalls".
    iSplitL "Hsuffix"; first by iApply (registered_retirement with "Hsuffix").
    iApply (drop_owner_counts with "Hdec Hcheck"). rewrite Hrelease.
    by iApply (counted_release with "Hlast").
  Qed.
End Registration.
