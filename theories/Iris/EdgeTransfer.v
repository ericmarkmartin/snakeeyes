From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing EdgeTransfer.
From SnakeEyes.Iris Require Import Ownership.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id}.
  Local Existing Instance objects_mapG.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Variable roots : gmultiset Id.
  Variable src : Id.
  Variable d : object_record Id.
  Variable pre post : list Id.
  Variable obj : Id.
  Local Notation changed := (detached h src d pre post).
  Local Notation kept := (omit_edge d pre post).
  Local Notation more := (roots ⊎ {[+ obj +]}).

  (* The caller acquires a temporary root precisely as one occurrence
     leaves the record. Publication of the shorter record precedes any
     user code triggered by releasing the temporary. *)
  Theorem take_edge :
    extra_edges d = pre ++ obj :: post ->
    object_store γ h roots -∗ object_fact γ src 1 d ==∗
    object_store γ changed more ∗ object_fact γ src 1 kept ∗ root γ obj.
  Proof.
    iIntros (Hslot) "Hs Hd". iDestruct (object_lookup with "Hs Hd") as %Hsrc.
    iDestruct "Hs" as "(%Hclosed & %Hrooted & Hmap & Hrs)".
    iMod (ghost_map_update (Some kept) with "Hmap Hd") as "[Hmap Hd]".
    iAssert (object_store γ changed roots) with "[Hmap Hrs]" as "Hs".
    { rewrite /object_store /detached. iFrame. iPureIntro.
      split; first exact (detached_closed _ _ _ _ _ _ Hsrc Hslot Hclosed).
      intros x Hx. apply live_insert. by apply Hrooted. }
    iMod (root_acquire _ _ _ obj with "Hs") as "[$ $]".
    { unfold detached. apply live_insert. exact (target_live _ _ _ _ _ _ Hsrc Hslot Hclosed). }
    by iFrame.
  Qed.

  Corollary take_reachable_edge :
    extra_edges d = pre ++ obj :: post -> reaches h roots src ->
    object_store γ h roots -∗ object_fact γ src 1 d ==∗
    object_store γ changed more ∗ object_fact γ src 1 kept ∗ root γ obj ∗
    ⌜mark changed more = mark h roots⌝.
  Proof.
    iIntros (Hslot Howner) "Hs Hd".
    iDestruct (object_lookup with "Hs Hd") as %Hsrc.
    iAssert (⌜heap_closed h ∧ rooted h roots⌝)%I as %[Hh Hr].
    { iDestruct "Hs" as "(%Hh & %Hr & _)". by iPureIntro. }
    iMod (take_edge Hslot with "Hs Hd") as "($ & $ & $)".
    iPureIntro. exact (transfer_mark _ _ _ _ _ _ Hsrc Hslot _ Hh Hr Howner).
  Qed.
End Transfer.
