From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction Unary Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant ListBuilderInstall ListBuilderRegister
  ListBuilderPublish ListBuilderSource ListBuilderTrack MemoryTable MemoryFrame MemoryApi MemoryGC
  ListNewFrame ListNew ListNewApi IndexedCode IndexError IndexRead ListSetFrame ListSetError ListFill
  ListSetRelease ListRetain ReferenceCode Retain.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (builder_rows token γ η ptr).
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (storage_construction effects).
  Local Notation shell := (builder_shell γ η ptr).
  Local Notation building := (list_building token ptr shell).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation registered := (list_registered token γ η ptr outside resident reserve effects).
  Local Notation new_spec := (create_spec model runtime building ListPayload).
  Local Notation set_spec := (fill_spec model runtime owned building ListPayload).

  Definition list_creator api :=
    (∃ e ready N rt tbl, list_new_entries e api ∗
      fntbl_entry (ln_calloc e) (memory_body rt MemDomain CallocOp) ∗
      fixed_allocator N rt MemDomain tbl ∗ calloc_callback (aligned_ticket token) MemDomain tbl ∗
      list_diagnostics model runtime e ∗ list_pool_supply model runtime ready e ∗
      list_discard runtime ready e ∗ list_tracking token γ η ptr outside resident reserve effects ready e)%I.

  Definition list_filler api :=
    (∃ env msg xdec, fntbl_entry api (setitem_body env msg xdec) ∗ array_checks env ∗
      fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index ∗
      rows_release_entries γ η ptr outside resident reserve effects rows xdec ∗
      assignment_globals runtime env msg ∗ list_invalid model runtime env msg)%I.

  Definition list_new_reference api :=
    (∃ helper inc, fntbl_entry api (ReferenceCode.impl_Py_NewRef helper) ∗
      fntbl_entry helper (ReferenceCode.impl__Py_NewRef inc) ∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Theorem wp_list_creator api :
    list_creator api -∗ new_spec api.
  Proof.
    iIntros "Hcreator". iDestruct "Hcreator" as (e ready N rt tbl)
      "(Hfn & Hcalloc & Htable & Hcallback & Hbad & Hsupply & Hdiscard & Htrack)".
    iApply (wp_PyList_New token model runtime ptr shell (untracked_list ready e) registered
      with "Hfn [Hcalloc Htable Hcallback] Hbad [Hsupply] [Hdiscard] [Htrack] []").
    - by iApply (wp_calloc_api with "Hcalloc Htable Hcallback").
    - by iApply (list_reserve_source with "Hsupply").
    - by iApply (list_cancel_discard with "Hdiscard").
    - by iApply (list_track_storage with "Htrack").
    - by iApply list_register_storage.
  Qed.

  Theorem wp_list_filler api :
    (∀ x w, on_item_release effects x w w) -> list_filler api -∗ set_spec api.
  Proof.
    iIntros (Hsame) "Hfiller". iDestruct "Hfiller" as (env msg xdec)
      "(Hfn & Hchecks & Hguard & Hrel & Hg & Herr)".
    iApply (wp_PyList_Fill token model runtime ptr shell owned env msg xdec with "[-Hguard] Hguard").
    iFrame "Hfn Hchecks Hg Herr". iSplitL "Hrel".
    - by iApply (wp_rows_release _ _ _ _ _ _ _ _ _ Hsame with "Hrel").
    - by iApply list_install_storage.
  Qed.

  Theorem wp_list_new_reference api :
    list_new_reference api -∗ newref_spec runtime receiver owned api.
  Proof.
    iIntros "Hnew". iDestruct "Hnew" as (helper inc) "(Hapi & Hhelper & Hinc)".
    iApply (wp_Py_NewRef with "Hapi Hhelper Hinc []"). by iApply rows_argument_counts.
  Qed.

  Theorem wp_linked_list_create client api :
    fntbl_entry client (impl_client_list_new api) -∗ list_creator api -∗ new_spec client.
  Proof.
    iIntros "Hfn Hmake". iApply (wp_create model runtime building ListPayload client api with "Hfn").
    by iApply wp_list_creator.
  Qed.

  Theorem wp_linked_list_fill client api :
    (∀ x w, on_item_release effects x w w) ->
    fntbl_entry client (impl_client_list_fill api) -∗ list_filler api -∗ set_spec client.
  Proof.
    iIntros (Hsame) "Hfn Hset".
    iApply (wp_fill model runtime owned building ListPayload client api with "Hfn").
    by iApply (wp_list_filler _ Hsame).
  Qed.

  (* The client creates a private list, promotes the borrowed element,
     installs that reference, then publishes the completed singleton. *)
  Theorem wp_linked_list_one client make set retain q y w :
    (∀ x s, on_item_release effects x s s) ->
    fntbl_entry client (impl_client_list_one make set retain) -∗
    list_creator make -∗ list_filler set -∗ list_new_reference retain -∗
    live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_ptr client q {{ one_post model runtime receiver owned ListPayload q y w }}.
  Proof.
    iIntros (Hsame) "Hfn Hmake Hset Hretain Hq Hw".
    iApply (wp_one model runtime receiver owned building ListPayload client make set retain
      with "Hfn [Hmake] [Hset] [Hretain] [] Hq Hw").
    - by iApply wp_list_creator.
    - by iApply (wp_list_filler _ Hsame).
    - by iApply wp_list_new_reference.
    - by iApply list_publish_view.
  Qed.
End Clients.
