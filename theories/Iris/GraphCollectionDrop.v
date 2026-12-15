From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed
  SequenceStorage SequenceProducts ArrayTransfer HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection.
From SnakeEyes.Iris Require Import Contract Ownership RootList SequenceStorage
  ArrayTransfer QueueSchedule Methods Realization GraphIndicator GraphRoots CountedGraph.

From SnakeEyes.Runtime Require Import Collections SequenceIterator GraphCollectionAPI Remainder.
From SnakeEyes.Iris Require Import Effects CollectionCall Collections ObjectCall Publication
  RealizeEffects RealizePublication RealizeOwned GraphHandles GraphCollection GraphCollectionAPI
  Reference ReuseInput.

Section Drop.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation ops := (operations cfg).
  Local Notation hold := (root γ).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation src := (source_id cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation result := (api_result Id Id).

  (* A root supplied by the caller cannot come from the queue, a
     retained occurrence or the pending indicator. This also covers
     the case where all four resources mention the same identity. *)
  Lemma external w rs err x :
    counted w rs err -∗ hold x -∗ ⌜x ∈ rs⌝.
  Proof.
    iIntros "(_ & _ & ((_ & Hs & _) & Hsaves & Hwaiting) & [_ He]) Hx".
    iAssert (list_roots γ (retained w ++ waiting w)) with "[Hsaves Hwaiting]" as "Hq".
    { rewrite list_roots_app. by iFrame. }
    destruct err as [e|].
    - iAssert (list_roots γ (x :: e :: (retained w ++ waiting w))) with "[Hx He Hq]" as "H".
      { rewrite !list_roots_cons. by iFrame. }
      iDestruct (list_roots_included with "Hs H") as %Hsub.
      iPureIntro. rewrite /total /with_indicator !list_to_set_disj_cons list_to_set_disj_app in Hsub.
      multiset_solver.
    - iAssert (list_roots γ (x :: (retained w ++ waiting w))) with "[Hx Hq]" as "H".
      { rewrite list_roots_cons. by iFrame. }
      iDestruct (list_roots_included with "Hs H") as %Hsub.
      iPureIntro. rewrite /total /with_indicator list_to_set_disj_cons list_to_set_disj_app in Hsub.
      multiset_solver.
  Qed.

  Lemma drop w rs err x :
    counted w rs err -∗ hold x -∗
    run (graph_drop γ) (Some x) (λ _, counted w (rs ∖ {[+ x +]}) err).
  Proof.
    iIntros "Hw Hx". iDestruct (external with "Hw Hx") as %Hx.
    iDestruct "Hw" as "(%Hsafe & Hw & ((%Hok & Hs & Hmap) & Hr) & He)".
    iApply (run_drop with "Hs Hx"). iIntros "Hs".
    have Hr : total (with_indicator rs err) (retained w) (waiting w) ∖ {[+ x +]} =
        total (with_indicator (rs ∖ {[+ x +]}) err) (retained w) (waiting w).
    { destruct err; rewrite /total /with_indicator; multiset_solver. }
    iEval (rewrite Hr) in "Hs". by iFrame.
  Qed.

  Lemma implementation :
    ⊢ release_spec (runtime cfg γ η δ ζ) (@eq (option Id)) loan Remainder.inert (graph_drop γ).
  Proof.
    iIntros "!>" (v obj w err) "Href Hw".
    iDestruct (reference_exact with "Href") as "[-> Href]".
    destruct obj as [x|]; last by iExists w; iFrame.
    iDestruct "Hw" as (rs) "Hw".
    iApply (run_wand (graph_drop γ) with "[Hw Href]").
    { iApply (drop w rs err x with "Hw Href"). }
    iIntros (_) "Hw". iExists w. iSplit; first done. by iExists _.
  Qed.

  Lemma release_spare w rs err x :
    counted w (rs ⊎ {[+ x +]}) err -∗ hold x ==∗ counted w rs err.
  Proof.
    iIntros "Hw Hx". iPoseProof (drop with "Hw Hx") as "H".
    iMod (realize_drop γ _ _ with "H") as (_) "Hw".
    by replace ((rs ⊎ {[+ x +]}) ∖ {[+ x +]}) with rs by multiset_solver.
  Qed.
End Drop.
