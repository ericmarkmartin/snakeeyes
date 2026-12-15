From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing.
From SnakeEyes.Iris Require Import Ownership Collection Tracing.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id}.
  Local Existing Instance objects_mapG.
  Local Existing Instance objects_rootsG.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id).

  Definition prior_retirements γ h : iProp Σ :=
    ([∗ map] x ↦ record ∈ h,
       match record with Some _ => emp | None => retired γ x end)%I.

  Lemma split_records γ h :
    ([∗ map] x ↦ record ∈ h, x ↪[heap_name γ] record) ==∗
    group_facts γ (records h) ∗ prior_retirements γ h.
  Proof.
    rewrite /group_facts /records big_sepM_omap /prior_retirements -big_sepM_sep.
    iIntros "H". iApply big_sepM_bupd. iApply (big_sepM_impl with "H").
    iIntros "!#" (x [d|] _) "H".
    - iModIntro. by iFrame.
    - iSplitR; first done. iApply (ghost_map_elem_persist with "H").
  Qed.

  Lemma split_roots γ rs :
    own (root_name γ) (◯ rs) -∗ [∗ mset] x ∈ rs, root γ x.
  Proof.
    induction rs as [|x rs IH] using gmultiset_ind.
    - by iIntros "_".
    - rewrite big_sepMS_disj_union big_sepMS_singleton -gmultiset_op auth_frag_op own_op.
      iIntros "[$ H]". iApply (IH with "H").
  Qed.

  (* Import a closed snapshot under fresh names. This is a logical
     allocation and requires a separate representation proof at a
     concrete runtime boundary. Duplicate roots remain independent. *)
  Lemma bootstrap_graph h rs :
    heap_closed h -> rooted h rs ->
    ⊢ |==> ∃ γ, tracing_state γ h rs ∗ prior_retirements γ h ∗
      [∗ mset] x ∈ rs, root γ x.
  Proof.
    iIntros (Hheap Hroots).
    iMod (ghost_map_alloc h) as (heap) "[Hheap Hrecords]".
    iMod (own_alloc (● rs ⋅ ◯ rs)) as (roots) "[Hroots Hall]".
    { by apply auth_both_valid_discrete. }
    set γ := ObjectNames heap roots.
    iMod (split_records γ h with "Hrecords") as "[Hfacts Hdead]".
    iPoseProof (split_roots γ rs with "Hall") as "Hall".
    iModIntro. iExists γ. iFrame "Hfacts Hdead Hall".
    rewrite /object_store /γ /=. by iFrame.
  Qed.
End Graph.
