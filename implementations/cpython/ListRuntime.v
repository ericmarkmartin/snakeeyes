From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRows.

Local Open Scope Z_scope.

Section ListRuntime.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Implicit Types (w : sequence_world Id) (x y : Id)
    (header : sequence_header Id) (items : list Id) (roots : gmultiset Id).

  (* A protected resident can be passed more than once, for example
     when a list is appended to itself. Other arguments carry a root. *)
  Definition list_handle p x : iProp Σ :=
    (⌜p = ptr x⌝ ∗ (root γ x ∨ ⌜resident x⌝))%I.

  Definition residents_live w := ∀ x, resident x -> live (sequence_heap w) x.

  (* Mutation and private construction share count ownership. Only the
     collection of rows available to public reads changes. *)
  Definition list_runtime_rows (rows : sequence_world Id -> iProp Σ) w (err : option loc) : iProp Σ :=
    (∃ roots pool, ⌜residents_live w⌝ ∗ sequence_store γ η w roots ∗
      physical_counts ptr (λ _, outside) (sequence_heap w) roots ∗ upper_words ptr (sequence_heap w) ∗
      rows w ∗ reserve pool err)%I.

  Definition list_runtime w err := list_runtime_rows (list_rows token γ η ptr) w err.

  Lemma list_handle_live w roots p x :
    residents_live w -> sequence_store γ η w roots -∗ list_handle p x -∗
    ⌜p = ptr x ∧ live (sequence_heap w) x⌝.
  Proof.
    iIntros (Hr) "Hs [%Hp [Hx|%Hx]]"; iSplit; try done.
    - by iApply (sequence_root_live with "Hs Hx").
    - by iPureIntro; apply Hr.
  Qed.

  Lemma residents_put w x header phase :
    residents_live w -> residents_live (put_payload w x header phase).
  Proof. intros Hr y Hy. by apply live_insert, Hr. Qed.

  Variable effects : sequence_effects Id loc.

  (* A new strong edge consumes the temporary retain performed by
     insertion or append. All roots held by clients remain unchanged. *)
  Lemma insert_edge w roots x y header items j :
    live (sequence_heap w) y ->
    let after := put_payload w x header (Published ListPayload (insert_at items j y)) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header ListPayload (insert_at items j y) ∗
    ⌜array_insert (storage_arrays effects) x items w j y (Result.Returned tt) after⌝.
  Proof.
    iIntros (Hy after) "Hseq Hpub".
    iMod (root_from_sequence _ _ _ _ _ Hy with "Hseq") as "[Hseq Hy]".
    iMod (insert_list effects _ _ _ _ _ _ _ j with "Hseq Hpub Hy") as "(Hseq & $ & Hy & $)".
    iMod (release_sequence_root with "Hseq Hy") as "Hseq".
    have Hsame : (roots ⊎ {[+ y +]}) ∖ {[+ y +]} = roots.
    { apply gmultiset_eq. intros z. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    rewrite Hsame. by iModIntro.
  Qed.

  Lemma append_edge w roots x y header items :
    live (sequence_heap w) y ->
    let after := put_payload w x header (Published ListPayload (items ++ [y])) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header ListPayload (items ++ [y]) ∗
    ⌜append_call (storage_arrays effects) x items w y (Result.Returned tt) after⌝.
  Proof.
    iIntros (Hy after) "Hseq Hpub".
    iPoseProof (insert_edge _ _ _ _ _ _ (length items) Hy with "Hseq Hpub") as "Hinsert".
    by iEval (rewrite insert_at_end) in "Hinsert".
  Qed.
End ListRuntime.
