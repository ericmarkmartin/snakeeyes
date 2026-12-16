From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ReleaseCounts
  Immortal CountWord Decrement Release ReservePool ListRuntime DropContinuation.

Local Open Scope Z_scope.

Section Last.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable rows : sequence_world Id -> iProp Σ.
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation zero := (dying γ η ptr outside resident reserve rows).
  Local Notation count := (external_count (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x : Id).

  (* A unique root together with a physical one. Logical uniqueness on
     its own does not rule out a saturated count. The caller supplies
     the corresponding root as usual, possibly from a builder slot. *)
  Definition last_reference x w err : iProp Σ :=
    (∃ roots pool,
      ⌜x ∉ roots⌝ ∗ ⌜count (sequence_heap w) x = 0%nat⌝ ∗ ⌜residents_live resident w⌝ ∗
      sequence_store γ η w (roots ⊎ {[+ x +]}) ∗
      other_counts ptr (λ _, outside) (sequence_heap w) roots x ∗
      rows w ∗ reserve pool err ∗ low_count (ptr x) 1 ∗ upper_half (ptr x))%I.

  Lemma last_runtime x w err : last_reference x w err -∗ runtime w err.
  Proof.
    iIntros "H". iDestruct "H" as (roots pool Hfree Hzero Hr)
      "(Hseq & [Hcells Hhigh] & Hrows & Hreserve & Hlo & Hhi)".
    iAssert (⌜live (sequence_heap w) x⌝)%I as %[d Hd].
    { iDestruct "Hseq" as "(_ & (_ & %Hlive & _) & _)".
      iPureIntro. apply Hlive. multiset_solver. }
    iExists (roots ⊎ {[+ x +]}), pool. iFrame "Hseq Hrows Hreserve". iSplit; first done.
    iApply (restore_count _ _ _ _ _ _ _ Hd with "[Hcells Hhigh] Hlo Hhi").
    - rewrite Hzero multiplicity_disj_union multiplicity_singleton_eq.
      rewrite elem_of_multiplicity in Hfree.
      replace (multiplicity x roots) with 0%nat by lia. by split; last left.
    - iFrame "Hhigh". iApply (big_sepM_mono with "Hcells"). intros y entry Hy.
      have Hne : x ≠ y. { intros ->. rewrite lookup_delete_eq in Hy. discriminate. }
      rewrite /count_cell multiplicity_disj_union multiplicity_singleton_ne; last congruence.
      by rewrite Nat.add_0_r.
  Qed.

  Theorem wp_drop_last xdec dealloc x w err (Q : iProp Σ) :
    xdecref_entries xdec dealloc -∗ root γ x -∗ last_reference x w err -∗
    (zero x w err -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}) -∗
    WP call_ptr xdec (ptr x) {{ _, Q }}.
  Proof.
    iIntros "Hentries Hroot Hw Hrun".
    iDestruct "Hw" as (roots pool Hfree Hzero Hr)
      "(Hseq & Hothers & Hrows & Hreserve & Hlo & Hhi)".
    iDestruct (sequence_root_live with "Hseq Hroot") as %[d Hd].
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hcount _]".
    destruct Hq as [Hbad| ->]; first discriminate.
    iApply (wp_xdec_nonnull with "Hentries"). iExists 1, 1%Qp.
    iFrame "Hcount". iSplit; first done. rewrite /release_next /=.
    iIntros "Hzero". iApply fupd_wp.
    iMod (release_sequence_root with "Hseq Hroot") as "Hseq".
    have Hrest : (roots ⊎ {[+ x +]}) ∖ {[+ x +]} = roots by multiset_solver.
    iEval (rewrite Hrest) in "Hseq". iModIntro. iApply "Hrun".
    iExists roots, pool, d. by iFrame.
  Qed.
End Last.
