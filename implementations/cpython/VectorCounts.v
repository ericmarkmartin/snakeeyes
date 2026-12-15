From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Calls VectorCall.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import CountedIdentity ReferenceCounts ReleaseCounts
  CheckCall VectorFields VectorBridge VectorComparison.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {K S E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable m : vector_model heap Id K S E.
  Variable resolve : heap -> Id -> option addr.

  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).

  Lemma counted_check_live : ⊢ check_live runtime owned.
  Proof.
    iIntros "!>" (p z h) "[-> Hz] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
    iDestruct (root_live with "Hstore Hz") as %Hlive.
    by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]".
  Qed.

  Lemma counted_vector_locations :
    (forall h x, live h x -> live (heap_of m h) x) ->
    ⊢ vector_locations m runtime owned ptr.
  Proof.
    intros Hgraph. iIntros "!>" (p x h) "[-> Hx] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
    iDestruct (root_live with "Hstore Hx") as %Hlive.
    iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[#Hb _]".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin.
    iPureIntro. split; first done. split; [lia|by apply Hgraph].
  Qed.

  Definition counted_vector_fields : iProp Σ :=
    (□ ∀ h f, ⌜live h f⌝ -∗ state h None -∗
      ⌜is_Some (resolve h f) ↔ dispatch (calls m) h f = VectorCall⌝ ∗
      ∃ info, vector_fields (ptr f) (resolve h f) info ∗
      (vector_fields (ptr f) (resolve h f) info -∗ state h None))%I.

  Lemma counted_vector_access :
    counted_vector_fields -∗ vector_target_access m runtime owned resolve.
  Proof.
    iIntros "#Hfields !>" (p f h) "[-> Hf] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
    iDestruct (root_live with "Hstore Hf") as %Hlive.
    iDestruct ("Hfields" $! h f with "[] Hstate") as "[$ Hview]"; first done.
    iDestruct "Hview" as (info) "[Hslot Hclose]". iExists info. iFrame "Hslot".
    iIntros "Hview". iSplitL "Hf"; first by iFrame.
    iExists roots. iFrame. by iApply "Hclose".
  Qed.
End Counts.
