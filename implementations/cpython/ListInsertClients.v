From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.Array.
From SnakeEyes.CAPI Require Import Ternary Ssize Status Binding Array.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListServices ListRuntime ListAppendApi ListInsert ListInsertApi.

Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable effects : sequence_effects Id loc.
  Local Notation reserve := (reserve_heap o c d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).


  Theorem wp_PyList_Insert_binding env e ins api :
    resize_allowed interp effects -> insert_entries env e ins api -∗
    list_services token o c d e -∗ Iris.Array.list_insert_spec arrays runtime receiver index_value
      (int_binding status_code (array_write_call api)).
  Proof.
    intros Hfail. rewrite -list_insert_spec_equiv. by apply wp_PyList_Insert.
  Qed.

  Theorem wp_linked_list_insert env e ins client api p iv j q x y w items :
    resize_allowed interp effects -> val_to_Z iv ssize_t = Some j ->
    contents arrays ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_insert api) -∗ insert_entries env e ins api -∗
    list_services token o c d e -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_three client p iv q {{ v, receiver q y ∗
      list_write_post runtime receiver (array_insert arrays x items w j y) p x v }}.
  Proof.
    iIntros (Hfail Hiv Hitems) "Hclient Hentries Hservices Hp Hq Hw".
    iApply (wp_list_insert_client _ _ _ _ _ _ _ _ _ _ _ _ _ Hiv Hitems
      with "Hclient [Hentries Hservices] Hp Hq Hw").
    by iApply (wp_PyList_Insert with "Hentries Hservices").
  Qed.
End Clients.
