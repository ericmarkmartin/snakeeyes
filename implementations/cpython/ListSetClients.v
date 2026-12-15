From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.Array.
From SnakeEyes.CAPI Require Import Reference Array Ternary Status Ssize Binding.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ReferenceCode
  IndexedCode IndexError ListRuntime ListRetain ListSetApi.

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
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).

  Theorem wp_PyList_SetItem_binding env msg xdec api :
    (∀ x w, on_item_release effects x w w) ->
    list_set_entries token γ η ptr outside resident reserve effects env msg xdec api -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    Iris.Array.list_set_spec arrays runtime receiver index_value (array_retained owned)
      (int_binding status_code (array_write_call api)).
  Proof.
    intros Hsame. rewrite -list_set_spec_equiv. by apply wp_PyList_SetItem.
  Qed.

  (* The generated caller retains its argument before the stealing
     call. Its original handle is still available on either outcome. *)
  Theorem wp_linked_list_set env msg xdec client api inc xinc step p iv i q x y w items :
    (∀ z s, on_item_release effects z s s) ->
    val_to_Z iv ssize_t = Some i -> contents arrays ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_set api inc) -∗
    fntbl_entry inc (impl_Py_IncRef xinc) -∗ fntbl_entry xinc (impl_Py_XINCREF step) -∗
    fntbl_entry step impl_Py_INCREF -∗
    list_set_entries token γ η ptr outside resident reserve effects env msg xdec api -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p iv q {{ v, live_argument receiver q (Some y) ∗
      list_write_post runtime receiver (list_replace arrays x items w i y) p x v }}.
  Proof.
    iIntros (Hsame Hiv Hitems) "Hclient Hinc Hxinc Hstep Hentries Hvalid Hp Hq Hw".
    iApply (wp_list_set_client runtime receiver owned arrays client api inc p iv i q x y w items
      Hiv Hitems with "Hclient [Hinc Hxinc Hstep] [Hentries Hvalid] Hp Hq Hw").
    - by iApply (wp_list_incref with "Hinc Hxinc Hstep").
    - by iApply (wp_PyList_SetItem with "Hentries Hvalid").
  Qed.
End Clients.
