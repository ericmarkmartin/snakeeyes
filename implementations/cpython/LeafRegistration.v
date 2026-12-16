From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts LinkCounts
  ReservePool ListRows ListRuntime LastReference LeafCounts LeafAllocation.

Local Open Scope Z_scope.

Section Register.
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
  Local Notation last := (last_reference γ η ptr outside resident reserve rows).

  Definition add_leaf x cls w := SequenceWorld (insert_leaf (sequence_heap w) x cls) (payloads w).

  (* The allocator provides the new object's two count halves. The
     object store provides freshness of all existing roots and edges.
     Retain the physical one for a possible last-reference release. *)
  Lemma register_leaf x cls w err :
    sequence_heap w !! x = None -> outside x = 0%nat -> is_class (sequence_heap w) cls ->
    runtime w err -∗ low_count (ptr cls) (max_int u32) -∗
    low_count (ptr x) 1 -∗ upper_half (ptr x) ==∗
    ⌜~ resident x ∧ payloads w !! x = None⌝ ∗
    root γ x ∗ object_fact γ x 1 (leaf_record cls) ∗
    low_count (ptr cls) (max_int u32) ∗ last x (add_leaf x cls w) err.
  Proof.
    iIntros (Hfresh Hout Hclass) "Hw Hsat Hone Hhi".
    iDestruct "Hw" as (roots pool Hres)
      "((%Hconsistent & Hstore & Hauth) & Hcounts & Hupper & Hrows & Hreserve)".
    iAssert (⌜heap_closed (sequence_heap w) ∧ (∀ y, y ∈ roots -> live (sequence_heap w) y)⌝)%I
      as %[Hclosed Hroots].
    { iDestruct "Hstore" as "(%Hclosed & %Hroots & _)". done. }
    destruct (incoming_fresh _ _ _ Hclosed Hroots Hfresh) as [Hroot Hin].
    have Habs : payloads w !! x = None.
    { destruct (payloads w !! x) as [[h phase]|] eqn:Hx; last done.
      have Hobj := Hconsistent _ _ _ Hx. rewrite /object_at Hfresh in Hobj. done. }
    have Hne : x ≠ cls.
    { destruct Hclass as (t & bases & Hd & _). intros ->. rewrite /object_at Hfresh in Hd. done. }
    iDestruct (add_leaf_counts ptr outside _ _ _ _ Hfresh Hclass
      with "Hsat Hcounts Hupper") as "[Hsat Hothers]".
    iMod (object_allocate _ _ _ _ _ Hfresh (inserted_leaf_valid _ _ _ Hfresh Hclass)
      with "Hstore") as "[Hstore Hfact]".
    iMod (root_acquire _ _ _ x with "Hstore") as "[Hstore Hroot]".
    { exists (leaf_record cls). by rewrite /object_at lookup_insert_eq. }
    iModIntro. iFrame "Hroot Hfact Hsat".
    iSplit.
    { iPureIntro. split; last done. intros Hx. destruct (Hres x Hx) as [d Hd].
      rewrite /object_at Hfresh in Hd. done. }
    iExists roots, pool.
    iSplit. { iPureIntro. rewrite elem_of_multiplicity Hroot. lia. }
    iSplit.
    { iPureIntro. rewrite /external_count /add_leaf /= Hout (incoming_leaf _ _ _ Hfresh)
        multiplicity_disj_union multiplicity_singleton_ne; [by rewrite Hin|congruence]. }
    iSplit; first by iPureIntro; intros z Hz; apply live_insert, Hres.
    rewrite /sequence_store /add_leaf /=. iFrame.
    iPureIntro. intros y h phase Hy. rewrite /object_at /= /insert_leaf lookup_insert_ne.
    - by apply Hconsistent.
    - intros ->. simpl in Hy. rewrite Habs in Hy. discriminate.
  Qed.
End Register.
