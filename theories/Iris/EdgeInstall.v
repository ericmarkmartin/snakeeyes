From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing EdgeTransfer EdgeInstall
  WeakStorage WeakFrame.
From SnakeEyes.Iris Require Import Ownership WeakStorage.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id}.
  Local Existing Instance objects_mapG.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Variable rs : gmultiset Id.
  Variable src : Id.
  Variable d : object_record Id.
  Variable pre post : list Id.
  Variable obj : Id.
  Local Notation prior := (detached h src d pre post).
  Local Notation short := (omit_edge d pre post).
  Local Notation more := (rs ⊎ {[+ obj +]}).
  Hypothesis Hsrc : object_at h src d.
  Hypothesis Hslot : extra_edges d = pre ++ obj :: post.

  (* Transfer one occurrence from a caller's ledger into a stored
     edge. The root token is consumed in the same update as the
     source record. No callback can observe a gap between the two. *)
  Theorem give_edge :
    object_store γ prior more -∗ object_fact γ src 1 short -∗ root γ obj ==∗
    object_store γ h rs ∗ object_fact γ src 1 d.
  Proof.
    iIntros "Hs Hd Hx".
    iDestruct (root_live with "Hs Hx") as %Hlive.
    iMod (root_release with "Hs Hx") as "(%Hh & %Hr & Hmap & Hrs)".
    have Hcount : more ∖ {[+ obj +]} = rs by multiset_solver.
    rewrite Hcount in Hr. iEval (rewrite Hcount) in "Hrs".
    iMod (ghost_map_update (Some d) with "Hmap Hd") as "[Hmap $]".
    unfold object_at in Hsrc.
    iEval (rewrite /detached insert_insert (insert_id _ _ _ Hsrc) decide_True //) in "Hmap".
    iModIntro. rewrite /object_store. iFrame. iPureIntro.
    split; first exact (installed_closed _ _ _ _ _ Hsrc obj Hslot Hh Hlive).
    intros y Hy. exact (installed_live _ _ _ _ _ Hsrc y (Hr y Hy)).
  Qed.

  Corollary give_reachable_edge :
    reaches h rs src ->
    object_store γ prior more -∗ object_fact γ src 1 short -∗ root γ obj ==∗
    object_store γ h rs ∗ object_fact γ src 1 d ∗ ⌜mark prior more = mark h rs⌝.
  Proof.
    iIntros (Howner) "Hs Hd Hx".
    iMod (give_edge with "Hs Hd Hx") as "[Hs $]".
    iAssert (⌜heap_closed h ∧ rooted h rs⌝)%I as %[Hh Hr].
    { iDestruct "Hs" as "(%Hh & %Hr & _)". by iPureIntro. }
    iFrame. iPureIntro. exact (transfer_mark _ _ _ _ _ _ Hsrc Hslot _ Hh Hr Howner).
  Qed.
End Transfer.

Section Registry.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.

  Lemma give_slot γ κ (w : weak_world Id) rs src d pre post obj :
    object_at (weak_heap w) src d -> extra_edges d = pre ++ obj :: post ->
    weak_store γ κ (unlink w src d pre post) (rs ⊎ {[+ obj +]}) -∗
    object_fact γ src 1 (omit_edge d pre post) -∗ root γ obj ==∗
    weak_store γ κ w rs ∗ object_fact γ src 1 d.
  Proof.
    iIntros (Hsrc Hslot) "[Hs Hlinks] Hd Hx".
    iMod (give_edge γ (weak_heap w) rs src d pre post obj Hsrc Hslot
      with "Hs Hd Hx") as "[Hs $]". by iFrame.
  Qed.
End Registry.
