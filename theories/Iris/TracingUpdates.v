From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing.
From SnakeEyes.Iris Require Import Ownership Collection Tracing MethodGraph.

Section Updates.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id)
    (x : Id) (d : object_record Id).

  Lemma traced_allocate γ h rs x d :
    h !! x = None -> record_valid (<[x := Some d]> h) d ->
    tracing_state γ h rs ==∗ tracing_state γ (<[x := Some d]> h) rs.
  Proof.
    iIntros (Hfresh Hvalid) "[Hs Hfacts]".
    iMod (object_allocate _ _ _ _ _ Hfresh Hvalid with "Hs") as "[Hs Hd]".
    iModIntro. iFrame "Hs". rewrite /group_facts /records omap_insert /= big_sepM_insert.
    - by iFrame.
    - by rewrite lookup_omap Hfresh.
  Qed.

  Lemma traced_root γ h rs x :
    live h x -> tracing_state γ h rs ==∗ tracing_state γ h (rs ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros (Hx) "[Hs Hfacts]". iMod (root_acquire _ _ _ _ Hx with "Hs") as "[Hs $]".
    by iFrame.
  Qed.

  Lemma traced_retire γ h rs x d :
    object_at h x d -> x ∉ rs -> no_incoming h x ->
    tracing_state γ h rs ==∗ tracing_state γ (<[x := None]> h) rs ∗ retired γ x.
  Proof.
    iIntros (Hx Hfree Hedges) "[Hs Hfacts]".
    have Hlive : records h !! x = Some d by apply lookup_omap_id_Some.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hlive)) in "Hfacts".
    iDestruct "Hfacts" as "[Hd Hfacts]".
    iMod (object_retire _ _ _ _ _ Hfree Hedges with "Hs Hd") as "[Hs $]".
    iModIntro. iFrame "Hs". by rewrite /group_facts /records omap_insert.
  Qed.

  (* Establish the last-edge side condition from the proposed final
     graph. The runtime can still choose a different retirement policy. *)
  Lemma closed_after_retirement h x :
    heap_closed (<[x := None]> h) -> no_incoming h x.
  Proof.
    intros Hclosed y d Hne Hy Hedge.
    have Hrecord : object_at (<[x := None]> h) y d by rewrite /object_at lookup_insert_ne.
    destruct (proj1 (Hclosed y d Hrecord) x Hedge) as [v Hbad].
    rewrite /object_at lookup_insert_eq in Hbad. discriminate.
  Qed.

  Lemma traced_last γ h rs x d :
    object_at h x d -> x ∉ rs -> heap_closed (<[x := None]> h) ->
    tracing_state γ h (rs ⊎ {[+ x +]}) -∗ root γ x ==∗
      tracing_state γ (<[x := None]> h) rs ∗ retired γ x.
  Proof.
    iIntros (Hx Hfree Hclosed) "Hs Hx".
    iMod (traced_drop with "Hs Hx") as "Hs".
    iApply (traced_retire _ _ _ _ _ Hx Hfree with "Hs"). by apply closed_after_retirement.
  Qed.
End Updates.
