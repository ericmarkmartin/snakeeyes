From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed
  SequenceStorage SequenceProducts ArrayTransfer HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection.
From SnakeEyes.Iris Require Import Contract Ownership RootList SequenceStorage
  ArrayTransfer QueueSchedule Methods Realization GraphIndicator GraphRoots CountedGraph.

From SnakeEyes.Runtime Require Import Collections SequenceIterator GraphCollectionAPI.
From SnakeEyes.Iris Require Import Effects CollectionCall Collections ObjectCall Publication
  RealizeEffects RealizePublication RealizeOwned GraphHandles GraphCollection.

From SnakeEyes.Runtime Require Import EffectProgram Remainder.
From SnakeEyes.Iris Require Import Reference GraphCollectionAPI GraphCollectionDrop Remainder.

Section Remaining.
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

  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation first := (convert cfg f n TuplePayload).
  Local Notation next := (convert cfg f n ListPayload).
  Local Notation answer := (once cfg f n).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation shape := (receipt cfg γ η).

  Definition records w :=
    (shape w TuplePayload (first w).1 ∗
      match (first w).1 with
      | Returned _ => shape (first w).2 ListPayload (next (first w).2).1
      | Raised _ => emp%I
      end)%I.

  Lemma exact_roots rs w :
    counted w rs None ==∗
    counted (answer w).2 (acquired rs (answer w).1) (pending (answer w).1) ∗
    success_refs hold (answer w).1 ∗ records w.
  Proof.
    iIntros "Hw".
    iMod (perform cfg γ η δ ζ rs w f n TuplePayload with "Hw") as "(Hw & Htmp & Hfirst)".
    rewrite /records /once /bind. destruct (first w) as [[y|e] mid]; last by iFrame.
    iMod (perform cfg γ η δ ζ (rs ⊎ {[+ y +]}) mid f n ListPayload
      with "Hw") as "(Hw & Hresult & Hnext)".
    iEval (rewrite return_swap) in "Hw".
    iMod (release_spare cfg γ η δ ζ with "Hw Htmp") as "Hw".
    by iFrame.
  Qed.

  Variable base : collection_model state Id Id.
  Local Notation m := (model cfg base f n).
  Local Notation active := (runtime cfg γ η δ ζ).
  Local Notation source := (receiver cfg γ).
  Local Notation make k := (raw cfg γ η δ ζ f n k).
  Local Notation post := (Remainder.post m active source loan (@eq (option Id))
    inert src src).

  Lemma conclude w v :
    safe cfg w -> post w v -∗
    hold src ∗ success_refs hold (answer w).1 ∗ active (answer w).2 (pending (answer w).1).
  Proof.
    iIntros (Hsafe) "[[[_ Hx] _] H]". iDestruct "H" as (r last Hstep) "H".
    apply (computed cfg base f n w Hsafe) in Hstep as [-> ->].
    iFrame "Hx". destruct (answer w).1 as [y|e].
    - iDestruct "H" as "[Href $]". by iDestruct "Href" as (h _) "[_ $]".
    - by iDestruct "H" as "[_ $]".
  Qed.

  (* Run the same generic rule as the generated C client with a
     realizable, language-neutral implementation of both calls. *)
  Lemma execute w :
    hold src -∗ active w None ==∗
    hold src ∗ success_refs hold (answer w).1 ∗ active (answer w).2 (pending (answer w).1).
  Proof.
    iIntros "Hx Hw".
    iAssert ⌜safe cfg w⌝%I as %Hsafe. { iDestruct "Hw" as (rs) "[$ _]". }
    iPoseProof (run_remaining m active source loan (@eq (option Id)) (λ _, emp%I) inert
      (make TuplePayload) (make ListPayload) (graph_drop γ) src src w
      with "[] [] [] [] [Hx] Hw") as "H".
    - iApply (GraphCollectionAPI.implementation cfg γ η δ ζ f n TuplePayload base).
    - iApply (GraphCollectionAPI.implementation cfg γ η δ ζ f n ListPayload base).
    - iApply GraphCollectionDrop.implementation.
    - iIntros "!>" (h x) "$".
    - by iFrame.
    - iMod (realize_raw cfg γ η δ ζ f n TuplePayload src _ with "H") as (v) "H".
      iDestruct "H" as "[[_ Hnull]|H]".
      + iModIntro. iApply (conclude w None Hsafe). by iApply "Hnull".
      + iDestruct "H" as (h ->) "[_ H]".
        iMod (realize_raw cfg γ η δ ζ f n ListPayload src _ with "H") as (r) "[_ H]".
        iMod (realize_drop γ _ _ with "H") as (_) "H".
        iModIntro. by iApply (conclude w r Hsafe with "H").
  Qed.
End Remaining.
