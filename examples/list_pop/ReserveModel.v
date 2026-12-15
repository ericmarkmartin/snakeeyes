From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed SequenceStorage Result Slices.
From SnakeEyes.CPython Require Import ReservePool ListRegion.
From SnakeEyes.Examples.ListPop Require Import CPythonSlice.

Section Reserve.
  Context `{Countable Id}.
  Variable interp : loc.
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.

  (* Specialize the effects that can be observed by a NULL replacement
     of a single item. Leave unrelated operations to the ambient model. *)
  Definition reserve_slices : slice_model (sequence_world Id) Id loc :=
    {| arrays := storage_arrays effects;
       new_slice := new_slice base;
       is_slice := is_slice base;
       exact_tuple := exact_tuple base;
       copy_segment := copy_segment base;
       subscript := subscript base;
       assign_slice := assign_slice base;
       prepare := prepare base;
       resize_error := λ _ before e after,
         (∃ pool, e = selected_error interp pool) ∧ after = before;
       cleanup := λ xs before after,
         match xs with
         | [z] => on_item_release effects z before after
         | _ => Slices.cleanup base xs before after
         end |}.

  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma reserve_profile :
    signed_blocks token -> (∀ z w, on_item_release effects z w w) ->
    deletion_profile token interp effects reserve_slices.
  Proof.
    intros Hsigned Hsame. constructor; try done.
    intros x w pool. split; last done. by exists pool.
  Qed.
End Reserve.
