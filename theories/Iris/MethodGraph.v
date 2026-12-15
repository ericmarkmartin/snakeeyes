From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Methods.
From SnakeEyes.Iris Require Import Ownership Collection Tracing Methods MethodTruth.

Section MethodGraph.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id)
    (t : method_target Id) (v : Id).

  (* A callback may change a class entry while the dispatcher owns a
     captured method target. No root changes when this edge is replaced. *)
  Lemma traced_put_attribute γ h rs x d key v :
    object_at h x d -> live h v ->
    tracing_state γ h rs ==∗
      tracing_state γ (<[x := Some (put_attribute d key v)]> h) rs.
  Proof.
    iIntros (Hx Hv) "[Hs Hfacts]".
    have Hlookup : records h !! x = Some d by apply lookup_omap_id_Some.
    iDestruct (big_sepM_insert_acc _ _ _ _ Hlookup with "Hfacts") as "[Hd Hreplace]".
    iMod (object_put_attribute _ _ _ _ _ key _ Hv with "Hs Hd") as "[Hs Hd]".
    iModIntro. iFrame "Hs".
    rewrite /group_facts /records omap_insert /=. iApply ("Hreplace" with "Hd").
  Qed.

  Lemma traced_capture γ h rs t :
    target_live h t -> tracing_state γ h rs ==∗
    tracing_state γ h (add_target rs t) ∗ target_refs γ t.
  Proof.
    iIntros (Ht) "[Hs Hfacts]". iMod (root_target _ _ _ _ Ht with "Hs") as "[$ $]".
    by iFrame.
  Qed.

  Lemma traced_release γ h rs t :
    tracing_state γ h (add_target rs t) -∗ target_refs γ t ==∗ tracing_state γ h rs.
  Proof.
    iIntros "[Hs Hfacts] Ht". iMod (release_added_target with "Hs Ht") as "Hs". by iFrame.
  Qed.

  (* Acquire the result before dropping the target, including when
     the receiver, callable and result are all the same object. *)
  Lemma traced_return γ h rs t v :
    live h v -> tracing_state γ h (add_target rs t) -∗ target_refs γ t ==∗
      tracing_state γ h (rs ⊎ {[+ v +]}) ∗ root γ v.
  Proof.
    iIntros (Hv) "[Hs Hfacts] Ht".
    iMod (root_acquire _ _ _ _ Hv with "Hs") as "[Hs $]".
    have Hswap : add_target rs t ⊎ {[+ v +]} = add_target (rs ⊎ {[+ v +]}) t.
    { apply gmultiset_eq. intros x. destruct t as [f [a|]];
      rewrite /add_target /= !multiplicity_disj_union; lia. }
    iEval (rewrite Hswap) in "Hs".
    iMod (release_added_target with "Hs Ht") as "Hs". by iFrame.
  Qed.

  Lemma traced_drop γ h rs v :
    tracing_state γ h (rs ⊎ {[+ v +]}) -∗ root γ v ==∗ tracing_state γ h rs.
  Proof.
    iIntros "[Hs Hfacts] Hv". iMod (release_added with "Hs Hv") as "Hs". by iFrame.
  Qed.
End MethodGraph.
