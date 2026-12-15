From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRows
  ListRuntime ListDeleteCounts.

(* An operation with a finite reference-count budget may need to know
   the multiplicity of existing roots. Expose only the outer witness
   and keep it unchanged through read-only dispatch. *)
Section Roots.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.

  Definition list_runtime_at (roots : gmultiset Id) w (err : option loc) : iProp Σ :=
    (∃ pool, ⌜residents_live resident w⌝ ∗ sequence_store γ η w roots ∗
      physical_counts ptr (λ _, outside) (sequence_heap w) roots ∗ upper_words ptr (sequence_heap w) ∗
      list_rows token γ η ptr w ∗ reserve pool err)%I.

  Definition list_open_at (roots : gmultiset Id) w x header items : iProp Σ :=
    (⌜residents_live resident w⌝ ∗ sequence_store γ η w roots ∗
      physical_counts ptr (λ _, outside) (sequence_heap w) roots ∗
      upper_words ptr (sequence_heap w) ∗ published γ η x 1 header ListPayload items ∗
      other_lists token γ η ptr w x)%I.

  Lemma list_runtime_roots w err :
    list_runtime token γ η ptr outside resident reserve w err =
      (∃ roots, list_runtime_at roots w err)%I.
  Proof. done. Qed.

  Lemma list_open_roots w x header items :
    deletion_state token γ η ptr outside resident w x header items =
      (∃ roots, list_open_at roots w x header items)%I.
  Proof. done. Qed.
End Roots.
