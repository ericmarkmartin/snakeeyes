From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Slices Length ContainerSize.
From SnakeEyes.CAPI Require Import Indexed Array Reference Slices ContainerSize.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexReadApi ListReadApi
  ReleaseCode Release ListSetRelease Container ListSizeApi.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Calls Deletion Normalize ReadBounds.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Local Notation owned := (tested_reference γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).

  (* A nonnegative position can use the generated CPython guard
     directly. The unsigned adapter also covers still-negative positions. *)
  Definition pop_guard env i : iProp Σ :=
    ((⌜(0 ≤ i)%Z⌝ ∗ fntbl_entry (idx_valid env) impl_valid_index) ∨
      fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index)%I.

  Definition pop_reads get size i : iProp Σ :=
    (∃ se env, payload_helpers se ListItems ∗
      fntbl_entry size (container_body se ListItems) ∗
      read_entries ListStrong env get ∗
      read_errors (storage_arrays effects) runtime ListPayload env ∗ pop_guard env i)%I.

  Lemma linked_reads get size i :
    pop_reads get size i -∗
    container_size_spec list_size_view runtime receiver ListItems size ∗
    read_position (storage_arrays effects) runtime receiver owned alive address get i.
  Proof.
    iIntros "Hcalls". iDestruct "Hcalls" as (se env)
      "(Hhelpers & Hsize & Hget & Herr & Hguard)".
    iSplitL "Hhelpers Hsize"; first by iApply (wp_list_size with "Hhelpers Hsize").
    iApply bounded_read. iDestruct "Hguard" as "[[%Hi Hvalid]|Hvalid]".
    - iIntros (p iv items x w Hiv Hitems) "Hp Hw".
      by iApply (wp_list_read_nonnegative token γ η ptr outside resident reserve effects
        ListStrong env get p iv items x w i eq_refl Hiv Hi Hitems with "Hget Herr Hvalid Hp Hw").
    - iApply specialize_read.
      by iApply (wp_list_read token γ η ptr outside resident reserve effects
        ListStrong env get eq_refl with "Hget Herr Hvalid").
  Qed.

  Definition pop_cleanup dec : iProp Σ :=
    (∃ xdec, fntbl_entry dec (impl_Py_DecRef xdec) ∗
      list_release_entries token γ η ptr outside resident reserve effects xdec)%I.

  Lemma linked_cleanup dec :
    (∀ x w, on_item_release effects x w w) -> pop_cleanup dec -∗
    decref_spec runtime owned release dec.
  Proof.
    iIntros (Hsame) "Hdrop". iDestruct "Hdrop" as (xdec) "[Hapi Hdrop]".
    iDestruct "Hdrop" as (step dealloc check) "(Hxdec & Hdec & Hcheck & Hfree)".
    iApply bounded_drop.
    iApply (wp_Py_DecRef with "Hapi Hxdec Hdec Hcheck [Hfree]").
    by iApply (list_release_counts with "Hfree").
  Qed.

  Variable model : slice_model (sequence_world Id) Id loc.

  (* Only the splice remains an API contract here. The length, strong
     read and rollback drop operate on a common physical list and count
     store. Error services and deallocation are arguments to those WPs. *)
  Theorem wp_linked_pop client get splice size dec p iv n x items w :
    arrays model = storage_arrays effects ->
    (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_reads get size (pop_index (length items) n) -∗ pop_cleanup dec -∗
    delete_one model runtime receiver splice -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{
      pop_post model release runtime receiver owned p x w (pop_index (length items) n) }}.
  Proof.
    iIntros (Hmodel Hsame Hi Hitems) "Hclient Hread Hcleanup Hslice Hp Hw".
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
      as %(len & Hview & Hlen).
    iDestruct (linked_reads with "Hread") as "[Hsize Hget]".
    iPoseProof (linked_cleanup dec Hsame with "Hcleanup") as "Hdec".
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hclient").
    iApply (collect_calls_at model release runtime receiver owned alive address list_size_view
      get splice size dec p x items n w len ltac:(by rewrite Hmodel) Hview Hlen with "Hsize [Hget] Hslice Hdec [] Hp Hw").
    - by rewrite Hmodel.
    - by iApply test_counted.
  Qed.
End Linked.
