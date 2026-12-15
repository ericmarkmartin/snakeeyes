From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import own.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.

(* One logical root for each occurrence in an ordered collection of
   identities. Aliases contribute to multiplicity independently. *)
Section Roots.
  Local Existing Instance objects_rootsG.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (h : object_heap Id) (roots : gmultiset Id)
    (γ : object_names) (x : Id) (xs : list Id).

  Definition list_roots γ xs : iProp Σ :=
    ([∗ list] x ∈ xs, root γ x)%I.

  Lemma list_roots_cons γ x xs :
    list_roots γ (x :: xs) ⊣⊢ root γ x ∗ list_roots γ xs.
  Proof. by rewrite /list_roots big_sepL_cons. Qed.

  Lemma list_roots_app γ xs ys :
    list_roots γ (xs ++ ys) ⊣⊢ list_roots γ xs ∗ list_roots γ ys.
  Proof. by rewrite /list_roots big_sepL_app. Qed.

  Lemma list_roots_fragment γ x xs :
    list_roots γ (x :: xs) ⊣⊢
      own (root_name γ) (◯ (list_to_set_disj (x :: xs) : gmultiset Id)).
  Proof.
    induction xs as [|y xs IH] in x |- *.
    - by rewrite /list_roots big_sepL_cons big_sepL_nil right_id list_to_set_disj_cons
        list_to_set_disj_nil right_id_L.
    - by rewrite list_roots_cons IH /root -own_op -auth_frag_op
        list_to_set_disj_cons gmultiset_op.
  Qed.

  Lemma list_roots_included γ h roots xs :
    object_store γ h roots -∗ list_roots γ xs -∗
    ⌜list_to_set_disj xs ⊆ roots⌝.
  Proof.
    destruct xs as [|x xs].
    - iIntros "_ _". iPureIntro. rewrite list_to_set_disj_nil. apply gmultiset_empty_subseteq.
    - rewrite list_roots_fragment. iIntros "(_ & _ & _ & Hauth) Hxs".
      iDestruct (own_valid_2 with "Hauth Hxs") as %Hv.
      iPureIntro. apply auth_both_valid_discrete in Hv as [Hsub _].
      by apply gmultiset_included.
  Qed.

  Lemma list_roots_live γ h roots xs :
    object_store γ h roots -∗ list_roots γ xs -∗ ⌜Forall (live h) xs⌝.
  Proof.
    iIntros "Hs Hxs".
    iDestruct (list_roots_included with "Hs Hxs") as %Hsub.
    iDestruct "Hs" as "(_ & %Hlive & _)". iPureIntro.
    apply Forall_forall. intros x Hx. apply Hlive.
    rewrite -elem_of_list_to_set_disj in Hx. by multiset_solver.
  Qed.

  Lemma acquire_list_roots γ h roots xs :
    Forall (live h) xs -> object_store γ h roots ==∗
    object_store γ h (roots ⊎ list_to_set_disj xs) ∗ list_roots γ xs.
  Proof.
    induction xs as [|x xs IH]; iIntros (Hlive) "Hs".
    - rewrite list_to_set_disj_nil right_id_L /list_roots big_sepL_nil. by iFrame.
    - apply Forall_cons in Hlive as [Hx Hxs].
      iMod (IH Hxs with "Hs") as "[Hs Hxs]".
      iMod (root_acquire _ _ _ x Hx with "Hs") as "[Hs Hx]".
      rewrite list_roots_cons list_to_set_disj_cons (comm_L _ {[+ x +]}) assoc_L.
      by iFrame.
  Qed.

  Lemma release_list_roots γ h roots xs :
    object_store γ h roots -∗ list_roots γ xs ==∗
    object_store γ h (roots ∖ list_to_set_disj xs).
  Proof.
    induction xs as [|x xs IH] in roots |- *.
    - rewrite list_to_set_disj_nil. replace (roots ∖ ∅) with roots by multiset_solver.
      iIntros "$ _". done.
    - rewrite list_roots_cons list_to_set_disj_cons. iIntros "Hs [Hx Hxs]".
      iMod (root_release with "Hs Hx") as "Hs".
      replace (roots ∖ ({[+ x +]} ⊎ list_to_set_disj xs)) with
        (roots ∖ {[+ x +]} ∖ list_to_set_disj xs) by multiset_solver.
      by iApply (IH with "Hs Hxs").
  Qed.

  Lemma retain_list_member γ h roots xs x :
    x ∈ xs -> object_store γ h roots -∗ list_roots γ xs ==∗
    object_store γ h (roots ⊎ {[+ x +]}) ∗ list_roots γ xs ∗ root γ x.
  Proof.
    iIntros (Hx) "Hs Hxs". iDestruct (list_roots_live with "Hs Hxs") as %Hlive.
    iMod (root_acquire _ _ _ x with "Hs") as "[$ $]"; last by iFrame.
    by eapply Forall_forall.
  Qed.
End Roots.
