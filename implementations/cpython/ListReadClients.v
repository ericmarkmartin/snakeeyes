From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.Array.
From SnakeEyes.CAPI Require Import Indexed Array Reference Ssize Binding OptionalObject.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool IndexedCode IndexError
  IndexBounds IndexReadApi UnsignedIndex ListRuntime ListReadApi.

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
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation spec := (array_read_spec arrays runtime receiver owned alive address).
  Local Notation post := (array_read_post arrays runtime receiver owned alive address).
  Local Notation errors := (read_errors arrays runtime ListPayload).

  Theorem wp_list_read_binding access env api :
    family access = ListPayload ->
    read_entries access env api -∗ errors env -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    Iris.Array.read_spec arrays runtime receiver owned index_value pointer_value alive address
      (family access) (strong_access access) (projected_binding (array_read_call api) id).
  Proof. intros Hfamily. rewrite -array_read_spec_equiv. by apply wp_list_read. Qed.

  Theorem wp_linked_list_read access env client api :
    family access = ListPayload -> fntbl_entry client (read_client access api) -∗
    read_entries access env api -∗ errors env -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗ spec access client.
  Proof.
    iIntros (Hfamily) "#Hclient Hfn Herr Hvalid".
    iPoseProof (wp_list_read token γ η ptr outside resident reserve effects access env api Hfamily
      with "Hfn Herr Hvalid") as "#Hspec".
    iIntros "!>" (p iv items x w i Hiv Hitems) "Hp Hw".
    by iApply (wp_read_client _ _ _ _ _ _ access _ _ _ _ i _ _ _ Hiv Hitems
      with "Hclient Hspec Hp Hw").
  Qed.

  (* On a hit the original signed guard suffices, and the read
     preserves the entire mutable list representation. *)
  Theorem wp_linked_list_read_hit access env client api p iv items x w i y :
    family access = ListPayload -> val_to_Z iv ssize_t = Some i ->
    contents arrays ListPayload w x = Some items -> at_index items i = Some y ->
    fntbl_entry client (read_client access api) -∗ read_entries access env api -∗ errors env -∗
    fntbl_entry (idx_valid env) impl_valid_index -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜borrowed alive address w (Some y) v⌝ ∗
      (if access is ListStrong then optional_ref owned (Some y) v else emp) ∗ runtime w None }}.
  Proof.
    iIntros (Hfamily Hiv Hitems Hhit) "Hclient Hfn Herr Hvalid Hp Hw".
    have Hi : 0 ≤ i by rewrite /at_index in Hhit;
      destruct (i <? 0) eqn:Hi; [discriminate|by apply Z.ltb_ge].
    iPoseProof (wp_list_read_nonnegative token γ η ptr outside resident reserve effects access
      env api p iv items x w i Hfamily Hiv Hi Hitems with "Hfn Herr Hvalid Hp Hw") as "Hcall".
    destruct access; try discriminate; iApply (wp_forward_index _ api _ _ i _ Hiv with "Hclient");
      iApply (wp_wand with "Hcall"); iIntros (v) "[$ Hafter]";
      iDestruct "Hafter" as (out after Hread) "Hresult".
    all: inversion Hread; subst; [by simplify_eq|congruence].
  Qed.
End Clients.
