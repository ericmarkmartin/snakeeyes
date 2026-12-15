From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Slices.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Indexed Reference Slices.
From SnakeEyes.Palladium Require Import Language ReturnObject ListPop NamedTrace ErrorMapping.
From SnakeEyes.Examples.ListPop Require Import Code Calls Operation ReadBounds Linked MappedMethod.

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
  Context {Slot F : Type}.
  Variable effects : sequence_effects Id loc.
  Variable model : slice_model (sequence_world Id) Id loc.
  Variable base : runtime_model (sequence_world Id) Id Slot F.
  Variable identify : sequence_world Id -> loc -> Id.
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation method := (mapped_method base model release identify).
  Local Notation owned := (tested_reference γ ptr).

  (* Keep the original API effect and physical pending handle, even if
     two different exceptions are abstracted to a single identity. *)
  Definition linked_exit p x w (items : list Id) n v : iProp Σ :=
    (receiver p x ∗ ∃ out after steps,
      let mapped := identify_result identify after out in
      ⌜pop_effect model release x (pop_index (length items) n) w out after⌝ ∗
      ⌜update_run method n n x w steps (result_status mapped)
        ((after,result_channel mapped),pending_error mapped)⌝ ∗
      new_ref_result runtime owned out after v)%I.

  Lemma linked_exit_exact p x w items n v :
    contents (arrays model) ListPayload w x = Some items ->
    pop_post model release runtime receiver owned p x w (pop_index (length items) n) v ⊣⊢
      linked_exit p x w items n v.
  Proof.
    intros Hitems. iSplit; iIntros "[$ H]".
    - iDestruct "H" as (out after Hpop) "Href".
      destruct (mapped_execution base model release identify x n w items Hitems out after Hpop)
        as [steps Hrun].
      iExists out, after, steps. by iFrame.
    - iDestruct "H" as (out after steps) "(%Hpop & _ & Href)".
      iExists out, after. by iFrame.
  Qed.

  Theorem wp_linked_pop_method client get splice size dec p iv n x items w :
    arrays model = storage_arrays effects ->
    (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size (pop_index (length items) n) -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    slice_set_spec model runtime receiver true splice -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ linked_exit p x w items n }}.
  Proof.
    iIntros (Hmodel Hsame Hi Hitems) "Hclient Hread Hcleanup Hslice Hp Hw".
    iPoseProof (wp_linked_pop token γ η ptr outside resident reserve effects model
      client get splice size dec p iv n x items w Hmodel Hsame Hi Hitems
      with "Hclient Hread Hcleanup Hslice Hp Hw") as "Hpop".
    iApply (wp_wand with "Hpop"). iIntros (v) "Hresult".
    by iApply (linked_exit_exact p x w items n v ltac:(by rewrite Hmodel) with "Hresult").
  Qed.
End Linked.
