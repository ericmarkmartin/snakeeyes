From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  BuilderProfile TuplePack Packing BuildValue ObjectBuild GroupLifetime.
From SnakeEyes.Iris Require Import Contract Ownership RootList ArgumentList SequenceStorage
  GraphIndicator GraphRoots CountedGraph BuildValue PackState GroupState.

Section Construction.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Local Notation profile := (model policy empty none system).
  Local Notation state := (precise policy γ η ρ empty none system typ).
  Local Notation fault := (build_fault policy AllocationFailed).
  Local Notation roots := (list_roots γ).
  Local Notation heap := sequence_heap.
  Local Notation make := (assembled policy).
  Local Notation fresh := fresh_sequence.
  Local Notation header := (fresh_header (builder_effects policy) TuplePayload).
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (args : list (ownership * Id)).

  Definition used args w out after :=
    build profile ExplicitTuple args w out after ∧
    execution policy empty none ExplicitTuple args w out after.

  Definition debited rs args := rs ∖ list_to_set_disj (inputs Transfer args).
  Definition complete w args :=
    published γ η (fresh w) 1 header TuplePayload args.*2.

  Lemma after_transfer rs args t :
    list_to_set_disj (inputs Transfer args) ⊆ rs ->
    (rs ⊎ {[+ t +]}) ∖ list_to_set_disj (inputs Transfer args) =
      debited rs args ⊎ {[+ t +]}.
  Proof. unfold debited. intros Hsub. multiset_solver. Qed.

  (* Retain exclusive evidence of publication for later retirement.
     Transferred references turn into tuple edges before the first
     call into the parser. *)
  Theorem prepare w rs args loans :
    args ≠ [] -> over_budget policy args.*2 = false -> covers loans (inputs Retain args) ->
    state w rs None -∗ roots loans -∗ roots (inputs Transfer args) ==∗
      ⌜used args w (Returned (fresh w)) (make args.*2 w)⌝ ∗
      state (make args.*2 w) (debited rs args ⊎ {[+ fresh w +]}) None ∗
      complete w args ∗ root γ (fresh w) ∗ roots loans.
  Proof.
    iIntros (Hne Hbudget Hcover) "Hw Hl Hm".
    iDestruct (facts with "Hw") as %(_ & _ & _ & Hclass & _).
    iDestruct (arguments_live policy γ η ρ empty none system typ w rs args loans Hcover with "Hw Hl Hm") as %[_ Hsub].
    iEval (rewrite storage) in "Hw". iDestruct "Hw" as "(Hs & He & Hr)".
    iMod (build_group (builder_effects policy) empty profile eq_refl γ η w rs (fresh w)
      loans args Hne Hcover (fresh_sequence_absent w) Hclass with "Hs Hl Hm")
      as (after Hrun) "(Hs & Hp & Ht & Hl)".
    have Hitems : args.*2 ≠ [] by destruct args.
    have Heq := assembled_unique policy empty _ w after Hitems Hrun. subst after.
    iEval (rewrite (after_transfer rs args _ Hsub)) in "Hs".
    iModIntro. iSplit; last by rewrite storage; iFrame.
    iPureIntro. split; first done. by apply packed_first.
  Qed.

  (* An exception may itself be one of the transferred identities.
     Pin the exception first, then release each input occurrence. *)
  Theorem fail w rs args loans :
    args ≠ [] -> over_budget policy args.*2 = true -> covers loans (inputs Retain args) ->
    state w rs None -∗ roots loans -∗ roots (inputs Transfer args) ==∗
      ⌜used args w (Raised fault) w⌝ ∗
      state w (debited rs args) (Some fault) ∗ roots loans.
  Proof.
    iIntros (Hne Hbudget Hcover) "Hw Hl Hm".
    iDestruct (facts with "Hw") as %(_ & _ & _ & Hclass & _ & Hfault).
    iDestruct (arguments_live policy γ η ρ empty none system typ w rs args loans Hcover with "Hw Hl Hm") as %[Hitems Hsub].
    iAssert (⌜build profile ExplicitTuple args w (Raised fault) w⌝)%I as %Hrun.
    { iDestruct (hide with "Hw") as "[[Hw _] _]".
      iDestruct (empty_contents with "Hw") as %Hempty.
      iPureIntro. apply refines_build; try done.
      by apply failed_first. }
    iEval (rewrite storage) in "Hw". iDestruct "Hw" as "[(%Hc & Hs & Hmap) [He Hr]]".
    iAssert (run (graph_raise γ ρ) (Some fault)
      (λ _, object_store γ (heap w) (rs ⊎ {[+ fault +]}) ∗ error_slot γ ρ (Some fault))%I)
      with "[Hs He]" as "H".
    { iApply (run_install γ ρ _ _ _ _ Hfault with "Hs He"). iIntros "$ $". }
    iMod (realize_raise γ ρ _ _ with "H") as (_) "[Hs He]".
    iMod (release_list_roots with "Hs Hm") as "Hs".
    iEval (rewrite (after_transfer rs args _ Hsub)) in "Hs".
    iModIntro. iFrame "Hl". iSplit; last by rewrite storage; iFrame.
    iPureIntro. split; first done. by apply failed_first.
  Qed.
End Construction.
