From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts Slices RootDrain SequenceSplice GraphCollection GraphCollectionAPI GraphList
  GraphListEdit GraphListRelease GraphSplice.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList QueueSchedule
  ReleaseAll Realization RealizeEffects SequenceSplice GraphList GraphListRelease GraphDrain.

Section Splice.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation refs := (list_roots γ).
  Local Notation entries := (api_result (list Id) Id).
  Local Notation status := (api_result unit Id).
  Local Notation args := (Id * Z * Z * list Id)%type.
  Local Notation required w rs := (total rs (retained w) (waiting w)).
  Local Notation answer := (Runtime.GraphSplice.install cfg space).
  Implicit Types (w after : state) (rs : gmultiset Id) (x y : Id)
    (i j : Z) (xs ys : list Id) (h : sequence_header Id).

  Lemma change w rs x h xs i j ys :
    row w x h xs -> items_live (graph w) ys ->
    let saved := rev (segment xs i j) in
    store w rs None ==∗
    store (edit w x h (splice xs i j ys)) (pinned rs saved) None ∗ refs saved.
  Proof.
    iIntros (Hrow Hys saved) "Hw".
    iDestruct (open_list cfg γ η δ ζ _ _ _ _ _ Hrow with "Hw") as "(Hs & Hd & Hput)".
    iMod (detach (operations cfg) γ η _ _ _ _ _ i j ys Hys with "Hs Hd")
      as "(Hs & Hd & $ & _)".
    have Hcount : pinned (required w rs) saved = required w (pinned rs saved)
      by rewrite /pinned /total; multiset_solver.
    iEval (rewrite Hcount) in "Hs".
    by iApply ("Hput" $! (splice xs i j ys) (pinned rs saved) with "Hs Hd").
  Qed.

  Definition saved (out : entries) :=
    match out with Returned items => items | Raised _ => [] end.

  Definition commit : binding Σ args entries.
  Proof.
    refine {| run := λ a Φ, (∃ w rs h xs,
      let result := answer w a.1.1.1 h xs a.1.1.2 a.1.2 a.2 in
      let held := saved result.1 in
      ⌜row w a.1.1.1 h xs⌝ ∗ ⌜items_live (graph w) a.2⌝ ∗ store w rs None ∗
      (store result.2 (pinned rs held) (pending result.1) -∗ refs held -∗ Φ result.1))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow Hlive) "[Hw H]".
    iExists w,rs,h,xs. iFrame. do 2 (iSplit; first done).
    iIntros "Hw Hrefs". iApply "Hk". by iApply ("H" with "Hw Hrefs").
  Defined.

  Lemma realize_commit : realizable commit.
  Proof.
    iIntros ([[[x i] j] ys] Φ) "H". iDestruct "H" as (w rs h xs Hrow Hlive) "[Hw Hk]".
    iEval (cbn [fst snd]) in "Hk".
    iEval (rewrite /Runtime.GraphSplice.install) in "Hk".
    destruct (fits cfg space w x xs i j ys).
    - iMod (change w rs x h xs i j ys Hrow Hlive with "Hw") as "[Hw Hrefs]".
      iModIntro. iExists (Returned (rev (segment xs i j))). by iApply ("Hk" with "Hw Hrefs").
    - iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %[Hsafe _].
      iMod (GraphList.fail cfg γ η δ ζ w rs _ (memory_live cfg w Hsafe) with "Hw") as "Hw".
      iModIntro. iExists (Raised (memory cfg)).
      iApply ("Hk" with "[Hw] []"); [by rewrite /= pin_empty|by rewrite /list_roots big_sepL_nil].
  Qed.

  Variable drop : binding Σ Id unit.
  Local Notation drain := (drain_binding drop).

  Definition finish : binding Σ (list Id) status.
  Proof.
    refine {| run := λ xs Φ, run drain xs (λ _, Φ (Returned tt)) |}.
    iIntros (xs Φ Ψ) "H Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition worker := chain_binding commit finish.

  Lemma realize_finish : realizable drop -> realizable finish.
  Proof.
    iIntros (Hdrop xs Φ) "H".
    iMod (realize_drops drop Hdrop _ _ with "H") as (_) "H". by iExists (Returned tt).
  Qed.

  Lemma realize_worker : realizable drop -> realizable worker.
  Proof. intros Hdrop. apply realize_chain; [apply realize_commit|by apply realize_finish]. Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.
  Local Notation policy := (drops cfg γ η δ ζ R drop).

  Lemma run_worker w rs x h xs i j ys :
    row w x h xs -> items_live (graph w) ys ->
    policy -∗ store w rs None -∗
    run worker (x,i,j,ys) (λ out, ∃ after,
      ⌜trace cfg space R w rs x h xs i j ys out after⌝ ∗ store after rs (pending out))%I.
  Proof.
    iIntros (Hrow Hlive) "#Hdrop Hw".
    iExists w,rs,h,xs. iFrame. do 2 (iSplit; first done).
    cbn [fst snd]. rewrite /Runtime.GraphSplice.install /trace. destruct (fits cfg space w x xs i j ys).
    - iIntros "Hw Hrefs".
      iPoseProof (run_stack cfg γ η δ ζ R drop _ rs (segment xs i j)
        with "Hdrop Hw Hrefs") as "H".
      iApply (run_wand drain with "H"). iIntros (_) "H".
      iDestruct "H" as (after Htrace) "Hw". iExists after. iSplit; last done. by iPureIntro.
    - iIntros "Hw _". iExists w. iSplit; first by iPureIntro.
      by rewrite /= pin_empty.
  Qed.
End Splice.
