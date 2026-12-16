From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import Increment Immortal ReleaseCounts ReservePool
  ListRows ListRuntime DropContinuation LeafCounts.

Local Open Scope Z_scope.

Section Retirement.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Implicit Types (x cls : Id) (w : sequence_world Id).
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation last := (dying γ η ptr outside resident reserve rows).

  Definition remove_leaf x w :=
    SequenceWorld (<[x := None]> (sequence_heap w)) (payloads w).

  (* Retirement invalidates the identity. The zero word is still needed
     for physical reclamation, and the shared type stays immortal. *)
  Lemma retire_leaf x cls w err :
    ~ resident x -> payloads w !! x = None ->
    last x w err -∗ object_fact γ x 1 (leaf_record cls) -∗
    low_count (ptr cls) (max_int u32) ==∗
    runtime (remove_leaf x w) err ∗ retired γ x ∗
    low_count (ptr cls) (max_int u32) ∗ full_count (ptr x) 0 1.
  Proof.
    iIntros (Haway Habs) "Hlast Hfact Hsat".
    iDestruct "Hlast" as (roots pool d _ Hfree Hzero Hlive)
      "((%Hok & Hstore & Hauth) & Hothers & Hrows & Hreserve & Hcount)".
    iDestruct (object_lookup with "Hstore Hfact") as %Hx.
    iDestruct (store_closed with "Hstore") as %Hclosed.
    iDestruct (retire_leaf_counts _ _ _ _ _ _ Hx Hclosed with "Hsat Hothers")
      as "(Hsat & Hcounts & Hupper)".
    iMod (retire_last γ (λ _, outside) _ _ _ _ Hfree Hzero with "Hstore Hfact")
      as "[Hstore Hretired]".
    iModIntro. iFrame "Hsat Hretired Hcount".
    iExists roots, pool. rewrite /sequence_store /remove_leaf /=.
    iFrame. iSplit.
    - iPureIntro. intros y Hy. destruct (Hlive y Hy) as [t Ht].
      exists t. rewrite /object_at /= lookup_insert_ne; first done. congruence.
    - iPureIntro. intros y header phase Hy. rewrite /object_at /= lookup_insert_ne.
      + by apply Hok.
      + intros ->. simpl in Hy. rewrite Habs in Hy. discriminate.
  Qed.
End Retirement.
