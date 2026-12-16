From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants
  CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership RootList Reference Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP
  ParticipantSum TailService TailWP.

Definition tail_live {W Label} `{Countable Id} (heap : W -> object_heap Id)
    (plan : W -> Label -> list Id -> tail_decision Id Id) key :=
  ∀ w raw, heap_closed (heap w) -> Forall (live (heap w)) raw ->
    match plan w key raw with
    | AnswerNow out => live (heap w) (exit_identity out)
    | ForwardCall f xs => Forall (live (heap w)) (f :: xs)
    end.

Section Graph.
  Context {W Label : Type} `{Countable Id, !objectsG Σ Id}.
  Variable plan : W -> Label -> list Id -> tail_decision Id Id.
  Variable key : Label.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Hypothesis Hlive : tail_live heap plan key.
  Hypothesis Hraise : ∀ w raw e, plan w key raw = AnswerNow (Raised e) ->
    extra w None ==∗ extra w (Some e).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).

  Lemma direct_tail raw w r :
    plan w key raw = AnswerNow r ->
    refs raw -∗ runtime w None ==∗ refs raw ∗ success_refs hold r ∗ runtime w (pending r).
  Proof.
    iIntros (Hplan) "Hraw [Hg He]". iDestruct "Hg" as (rs) "[Hs _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (list_roots_live with "Hs Hraw") as %Hargs.
    pose proof (Hlive _ _ Hclosed Hargs) as Hr. rewrite Hplan in Hr.
    iMod (root_acquire _ _ _ _ Hr with "Hs") as "[Hs Hr]".
    destruct r as [y|e].
    - iModIntro. iFrame "Hraw Hr He". iExists _. by iFrame.
    - iMod (Hraise _ _ _ Hplan with "He") as "He".
      iModIntro. iFrame "Hraw He". iExists _. by iFrame.
  Qed.

  (* Acquire one independent root per occurrence. While the requester
     is suspended, any previously retaining graph edge can disappear.
     Dropping these temporary roots defers collection to the runtime. *)
  Lemma loan_tail raw w f xs :
    plan w key raw = ForwardCall f xs ->
    refs raw -∗ runtime w None ==∗ hold f ∗ refs xs ∗ runtime w None ∗
      (∀ t err, hold f -∗ refs xs -∗ runtime t err ==∗ refs raw ∗ runtime t err).
  Proof.
    iIntros (Hplan) "Hraw [Hg He]". iDestruct "Hg" as (rs) "[Hs _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (list_roots_live with "Hs Hraw") as %Hargs.
    pose proof (Hlive _ _ Hclosed Hargs) as Hr. rewrite Hplan in Hr.
    iMod (acquire_list_roots _ _ _ _ Hr with "Hs") as "[Hs Hnew]".
    iEval (rewrite list_roots_cons) in "Hnew". iDestruct "Hnew" as "[Hf Hxs]".
    iModIntro. iFrame "Hf Hxs". iSplitL "Hs He"; first by iFrame "He"; iExists _; iFrame.
    iIntros (t err) "Hf Hxs [Hg He]". iDestruct "Hg" as (roots) "[Hs Herr]".
    iMod (release_list_roots γ _ _ (f :: xs) with "Hs [Hf Hxs]") as "Hs".
    { rewrite list_roots_cons. by iFrame. }
    iModIntro. iFrame "Hraw He". iExists _. by iFrame.
  Qed.

  Context {Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding (tail_service plan) (program_part p).
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ runtime).
  Local Notation entry := (member_label member key).

  Theorem graph_tail_body :
    call_spec m shared hold (stack_call p δ) -∗
    body_spec m shared hold entry (stack_body p δ entry).
  Proof. apply (tail_body plan p member runtime hold δ key direct_tail loan_tail). Qed.
End Graph.
