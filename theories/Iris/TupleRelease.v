From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram LastRoot RootDrain TupleRelease.
From SnakeEyes.Iris Require Import Ownership Collection Tracing TracingUpdates RootList
  CountedGraph CountedTransition RegisteredRoots RegisteredHeap.

Section Tuple.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Implicit Types (h : object_heap Id) (t : Id) (rs : gmultiset Id)
    (d : object_record Id) (xs : list Id).

  (* The retirement fact is logical unavailability, not a claim that
     allocation storage has already been recycled or physically freed. *)
  Theorem transfer h rs t d xs :
    plain h t d xs -> last_root h rs t = true ->
    tracing_state γ h (rs ⊎ {[+ t +]}) -∗ root γ t ==∗
      tracing_state γ (<[t := None]> h) (pinned rs (rev xs)) ∗
      retired γ t ∗ list_roots γ (rev xs).
  Proof.
    iIntros (Hplain Hlast) "[Hs Hfacts] Ht".
    iDestruct (trace_valid with "Hs") as %[Hclosed _].
    iMod (acquire_list_roots γ h _ _ (ready _ _ _ _ Hplain Hclosed) with "Hs") as "[Hs $]".
    iMod (root_release with "Hs Ht") as "Hs".
    have Hrs : (rs ⊎ {[+ t +]} ⊎ list_to_set_disj (rev xs)) ∖ {[+ t +]} =
        pinned rs (rev xs) by rewrite /pinned; multiset_solver.
    iEval (rewrite Hrs) in "Hs".
    iApply (traced_retire γ h _ t d (proj1 Hplain) (outside _ _ _ _ _ Hplain Hlast)
      (last_isolated _ _ _ Hlast) with "[Hs Hfacts]"). by iFrame.
  Qed.

  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.

  Theorem transfer_counted h (w : W) rs err t d xs :
    plain h t d xs -> last_root h (with_indicator rs err) t = true ->
    whole γ η h w (register rs (Some t)) err -∗ root γ t ==∗
      whole γ η (<[t := None]> h) w (pinned rs (rev xs)) err ∗
      retired γ t ∗ list_roots γ (rev xs).
  Proof.
    intros Hplain Hlast. rewrite /whole /counted register_indicator.
    iIntros "(Hfacts & Hs & Hv & He) Ht".
    iMod (transfer h _ t d xs Hplain Hlast with "[Hs Hfacts] Ht")
      as "([Hs Hfacts] & $ & $)"; first by iFrame.
    have Hrs : pinned (with_indicator rs err) (rev xs) = with_indicator (pinned rs (rev xs)) err.
    { destruct err; rewrite /pinned /=; multiset_solver. }
    iEval (rewrite Hrs) in "Hs". by iFrame.
  Qed.
End Tuple.
