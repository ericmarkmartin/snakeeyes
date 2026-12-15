From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed
  SequenceStorage SequenceProducts ArrayTransfer HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection.
From SnakeEyes.Iris Require Import Contract Ownership RootList SequenceStorage
  ArrayTransfer QueueSchedule Methods Realization GraphIndicator GraphRoots CountedGraph.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation ops := (operations cfg).
  Local Notation hold := (root γ).
  Local Notation store := (queue γ η).
  Local Notation slot := (error_slot γ δ).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (f : failure) (n : Length.length_value maximum).

  (* The external multiset excludes the queue, retained occurrences
     and indicator. Each of those has a corresponding root assertion. *)
  Definition count w rs err : iProp Σ :=
    (⌜safe cfg w⌝ ∗ ghost_var ζ 1 w ∗
      store (graph w) (with_indicator rs err) (retained w) (waiting w) ∗ slot err)%I.

  Lemma counted_slot rs w e :
    total (with_indicator rs (Some e)) (retained w) (waiting w) =
    total rs (retained w) (waiting w) ⊎ {[+ e +]}.
  Proof. rewrite /total /with_indicator. multiset_solver. Qed.

  Lemma install_error rs w e :
    live (heap w) e ->
    count w rs None -∗ run (graph_raise γ δ) (Some e) (λ _, count w rs (Some e)).
  Proof.
    iIntros (Hlive) "(%Hsafe & Hw & ((%Hok & Hs & Hmap) & Hroots) & He)".
    iApply (run_install γ δ (heap w) _ e _ Hlive with "Hs He"). iIntros "Hs He".
    rewrite /count /queue counted_slot. by iFrame.
  Qed.

  Lemma clear_error rs w e :
    count w rs (Some e) -∗ run (graph_clear γ δ) tt (λ _, count w rs None).
  Proof.
    iIntros "(%Hsafe & Hw & ((%Hok & Hs & Hmap) & Hroots) & He)".
    iEval (rewrite counted_slot) in "Hs".
    iApply (run_clear_installed γ δ with "Hs He"). iIntros "Hs He".
    have Hr : (total rs (retained w) (waiting w) ⊎ {[+ e +]}) ∖ {[+ e +]} =
      total rs (retained w) (waiting w) by multiset_solver.
    iEval (rewrite Hr) in "Hs". by iFrame.
  Qed.

  Lemma raise rs w e :
    live (heap w) e -> count w rs None ==∗ count w rs (Some e).
  Proof.
    iIntros (Hlive) "H".
    iPoseProof (install_error rs w e Hlive with "H") as "H".
    iMod (realize_raise γ δ _ _ with "H") as (_) "H". done.
  Qed.

  Lemma clear rs w e :
    count w rs (Some e) ==∗ count w rs None.
  Proof.
    iIntros "H". iPoseProof (clear_error rs w e with "H") as "H".
    iMod (realize_clear γ δ _ _ with "H") as (_) "H". done.
  Qed.

  Definition receipt w k (out : api_result Id Id) :=
    match out with
    | Returned y => (published γ η y 1 (fresh_header ops k) k (waiting w) ∗
        ⌜ArrayTransfer.transferred ops (graph w) y k (waiting w)⌝)%I
    | Raised _ => emp%I
    end.

  Lemma commit rs w k y later :
    spare w = y :: later ->
    count w rs None ==∗
    count (committed cfg w k y later) (rs ⊎ {[+ y +]}) None ∗
    hold y ∗ receipt w k (Returned y).
  Proof.
    iIntros (Hspare) "(%Hsafe & Hw & Hs & He)".
    have Hafter := safe_commit cfg w k y later Hsafe Hspare.
    iMod (QueueSchedule.install γ η ops (graph w) rs _ _ y k
      (GraphCollection.fresh cfg w y later Hsafe Hspare) (classes _ _ Hsafe k)
      with "Hs") as "(Hs & Hpub & Hy & %Ht)".
    iMod (ghost_var_update (committed cfg w k y later) with "Hw") as "Hw".
    iModIntro. iFrame "Hy". iSplitL "Hw Hs He"; by iFrame.
  Qed.

  Local Lemma cancel_and_raise rs w f n k e :
    count w rs None ==∗ count (cancelled w f n k) rs (Some (report cfg e)).
  Proof.
    iIntros "(%Hsafe & Hw & Hs & He)".
    have Hafter := safe_cancel cfg w f n k Hsafe.
    iMod (QueueSchedule.cancel γ η (graph w) _ _ _ f n k with "Hs") as "Hs".
    iMod (ghost_var_update (cancelled w f n k) with "Hw") as "Hw".
    iApply (raise rs _ _ (fault_live _ _ Hafter e)). by iFrame.
  Qed.

  Lemma perform rs w f n k :
    let reply := convert cfg f n k w in
    count w rs None ==∗
    count reply.2 (with_return (@Some Id) rs reply.1) (pending reply.1) ∗
    success_refs hold reply.1 ∗ receipt w k reply.1.
  Proof.
    rewrite /convert. destruct (spare w) as [|y later] eqn:Hspare.
    - iIntros "H". iDestruct "H" as "[%Hsafe H]".
      iMod (raise rs w _ (memory_live _ _ Hsafe) with "[H]") as "Hw"; first by iFrame.
      by iFrame.
    - destruct (forecast _ _ _ _) as [e|].
      + iIntros "H". iMod (cancel_and_raise rs w f n k e with "H") as "Hw". by iFrame.
      + exact (commit rs w k y later Hspare).
  Qed.
End Graph.
