From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Resources Typing Sequences Length Framing.
From SnakeEyes.Iris Require Import RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import PopMeasurement.

Section Initial.
  Context `{Countable Id}.
  Variable w : sequence_world Id.
  Variable methods : gmap Id length_slot.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Variable fault : Id.
  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Local Notation start := (SequenceState w methods).
  Local Notation saved γ η := (other_payload γ η x y target contents).
  Local Notation source γ η := (initial γ η x header ListPayload items None).
  Local Notation h := (sequence_heap w).

  (* The initial world can hold other rows, including unrelated lists
     and unfinished builders. Extract only the payload permissions used
     by these two frames, counting the receiver once when x and y alias. *)
  Theorem bootstrap_world :
    heap_closed h -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live h fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ [x] ∗ graph_runtime objects γ id (sequence_extra fault γ η) start None ∗
      evidence (with_resource (saved γ η) (source γ η)) start.
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault.
    have Hrecord := Hconsistent _ _ _ Hx.
    iMod (bootstrap_graph h ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros z Hz. multiset_solver. }
    iMod (root_acquire γ h ∅ x (ex_intro _ _ Hrecord) with "Hs") as "[Hs Hx]".
    iMod (root_acquire γ h _ fault Hfault with "Hs") as "[Hs Hfault]".
    iMod (ghost_map_alloc (payloads w)) as (η) "[Ha Hrows]".
    iModIntro. iExists γ, η. iSplitL "Hx"; first by rewrite /list_roots big_sepL_singleton.
    iSplitL "Hs Hfault Ha".
    { rewrite state_store. iExists _. iFrame "Hfault".
      rewrite /sequence_store. by iFrame. }
    have Hlx : records h !! x = Some (sequence_record header (Published ListPayload items))
      by rewrite /records lookup_omap Hrecord.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hlx)) in "Hfacts".
    iEval (rewrite (big_sepM_delete _ _ _ _ Hx)) in "Hrows".
    iDestruct "Hfacts" as "[Hdx Hfacts]". iDestruct "Hrows" as "[Hpx Hrows]".
    rewrite resource_evidence; last done.
    iSplitL "Hdx Hpx".
    - rewrite /evidence /initial big_sepL_singleton /= /sequence_type /published /payload_fact.
      by iFrame "Hdx Hpx".
    - rewrite /other_payload. destruct (decide (x = y)) as [Heq|Hne]; first done.
      specialize (Hy Hne). have Hrecord' := Hconsistent _ _ _ Hy.
      have Hly : delete x (records h) !! y =
        Some (sequence_record target (Published ListPayload contents))
        by rewrite lookup_delete_ne // /records lookup_omap Hrecord'.
      have Hpy : delete x (payloads w) !! y = Some (target, Published ListPayload contents)
        by rewrite lookup_delete_ne.
      iDestruct (big_sepM_lookup _ _ _ _ Hly with "Hfacts") as "Hdy".
      iDestruct (big_sepM_lookup _ _ _ _ Hpy with "Hrows") as "Hpy".
      by iFrame "Hdy Hpy".
  Qed.
End Initial.
