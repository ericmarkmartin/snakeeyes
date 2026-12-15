From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  SequenceProducts ArrayTransfer QueueSchedule.
From SnakeEyes.Iris Require Import Ownership RootList SequenceStorage ArrayTransfer.

(* Authoritative roots account separately for the caller, the objects
   retained across calls and all occurrences still waiting to be read. *)
Section Queue.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (x y : Id)
    (saved xs : list Id).
  Local Notation roots := (list_roots γ).
  Local Notation store := (sequence_store γ η).

  Definition total rs saved xs := (rs ⊎ list_to_set_disj saved) ⊎ list_to_set_disj xs.
  Definition queue w rs saved xs : iProp Σ :=
    (store w (total rs saved xs) ∗ roots saved ∗ roots xs)%I.

  Lemma start w rs xs :
    items_live w xs -> store w rs ==∗ queue w rs [] xs.
  Proof.
    iIntros (Hlive) "(%Hconsistent & Hs & Hmap)".
    iMod (acquire_list_roots γ _ rs xs with "Hs") as "[Hs Hr]"; first by apply Forall_forall.
    iModIntro. rewrite /queue /total list_to_set_disj_nil right_id_L.
    iFrame "Hr". iSplitL; [by iFrame|by rewrite /list_roots big_sepL_nil].
  Qed.

  Lemma pin w rs saved xs x :
    live (sequence_heap w) x ->
    queue w rs saved xs ==∗ queue w (rs ⊎ {[+ x +]}) saved xs ∗ root γ x.
  Proof.
    iIntros (Hx) "[Hs Hr]".
    iMod (root_from_sequence _ _ _ _ _ Hx with "Hs") as "[Hs $]".
    have Hcount : total (rs ⊎ {[+ x +]}) saved xs = total rs saved xs ⊎ {[+ x +]}
      by rewrite /total; multiset_solver.
    rewrite /queue Hcount. by iFrame.
  Qed.

  Lemma unpin w rs saved xs x :
    queue w (rs ⊎ {[+ x +]}) saved xs -∗ root γ x ==∗ queue w rs saved xs.
  Proof.
    iIntros "[Hs Hr] Hx".
    iMod (release_sequence_root with "Hs Hx") as "Hs".
    have Hcount : total (rs ⊎ {[+ x +]}) saved xs ∖ {[+ x +]} = total rs saved xs
      by rewrite /total; multiset_solver.
    iEval (rewrite Hcount) in "Hs". by iFrame.
  Qed.

  Lemma spend w rs saved xs keep retire rest :
    xs = keep ++ retire ++ rest ->
    queue w rs saved xs ==∗ queue w rs (keep ++ saved) rest.
  Proof.
    iIntros (->) "[(%Hconsistent & Hs & Hmap) [Hprior Hxs]]".
    iEval (rewrite !list_roots_app) in "Hxs".
    iDestruct "Hxs" as "(Hheld & Hretire & Hrest)".
    iMod (release_list_roots with "Hs Hretire") as "Hs".
    have Hcount : total rs saved (keep ++ retire ++ rest) ∖ list_to_set_disj retire =
      total rs (keep ++ saved) rest.
    { rewrite /total !list_to_set_disj_app. multiset_solver. }
    iEval (rewrite Hcount) in "Hs". iModIntro. rewrite /queue list_roots_app. by iFrame.
  Qed.

  Lemma cancel w rs saved xs f n k :
    queue w rs saved xs ==∗ queue w rs (held f n k xs ++ saved) (unread f n k xs).
  Proof. iApply spend. exact (partition f n k xs). Qed.

  Context {E : Type}.
  Variable effects : sequence_effects Id E.

  Lemma install w rs saved xs y k :
    sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects k) ->
    queue w rs saved xs ==∗
    queue (copied effects w k y xs) (rs ⊎ {[+ y +]}) saved [] ∗
    published γ η y 1 (fresh_header effects k) k xs ∗ root γ y ∗
    ⌜transferred effects w y k xs⌝.
  Proof.
    iIntros (Hfresh Hclass) "(Hs & Hprior & Hxs)".
    iMod (materialize effects γ η w y k (rs ⊎ list_to_set_disj saved) xs Hfresh Hclass
      with "Hs Hxs") as "(Hs & $ & $ & $)".
    have Hcount : total (rs ⊎ {[+ y +]}) saved [] =
        (rs ⊎ list_to_set_disj saved) ⊎ {[+ y +]}.
    { rewrite /total list_to_set_disj_nil right_id_L. multiset_solver. }
    iModIntro. rewrite /queue Hcount. iFrame "Hs Hprior". by rewrite /list_roots big_sepL_nil.
  Qed.
End Queue.
