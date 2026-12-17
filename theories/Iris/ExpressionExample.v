From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing FrameScopes ReplyRoots CompilerScene
  ExpressionRun ExpressionSurface ExpressionScene ExpressionTrace ExpressionGraph.
From SnakeEyes.Iris Require Import Contract Ownership Collection Publication ScalarLoan PrivateReply
  CountedTransition RegisteredResult RegisteredTake RegisteredSweep RegisteredProjection
  Realization ExpressionClient ExpressionProgram ExpressionSurface.
Require SnakeEyes.Runtime.EvalScene SnakeEyes.Iris.EvalExample SnakeEyes.Iris.CompilerExample.

Local Notation svc := ExpressionScene.services.
Local Notation compiler := (ExpressionSurface.selected svc).
Local Notation evaluator := ExpressionScene.evaluator_ops.

Lemma safe : supported compiler evaluator pool.
Proof.
  split.
  - exact (compiler_support _ _ compiler_live compiler_state _ _
      (projects (Some Compilation.Expression)) (CompilerExample.safe _)).
  - apply (evaluator_support _ _ evaluator_live frame_state EvalScene.services).
    + intros g w. rewrite /EvalProgram.find /EvalBuiltins.run /EffectProgram.bind.
      cbn [ExpressionScene.evaluator_ops EvalProgram.names ExpressionScene.names
        EvalScene.services EvalScene.names EvalBuiltins.lookup eval_part].
      by destruct (EvalScene.resolve g (frame_state w)) as [[x|e] t].
    + done.
    + done.
    + exact dispatch_result.
    + exact EvalExample.safe.
Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_varG Σ (state * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (private_roots γ pool η).
  Local Notation service := (ExpressionSurface.logical svc pool γ η).
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation store h := (counted γ h η).
  Local Notation reply h := (returned γ h η).

  Theorem logical_ok sc :
    ⊢ spec (ExpressionRun.project (model svc sc)) (valid_defaults (engine svc sc))
      current (logical_handle scalar) (logical_handle (root γ)) service.
  Proof.
    exact (ExpressionSurface.logical_ok svc sc (matches sc) (certified sc) pool γ η safe).
  Qed.

  Lemma realize : realizable service.
  Proof. exact (ExpressionSurface.realize svc pool γ η). Qed.

  Definition protected k :=
    (facts (held k) ∗ root γ EvalScene.global_id ∗
      reply (held k) base (outcome k) (final k) ∗ retired_facts γ (initial_dead k))%I.

  Definition caller k :=
    (facts (held k) ∗ root γ EvalScene.global_id ∗ root γ (reply_id (outcome k)) ∗
      store (held k) (final k) (active k) None ∗ retired_facts γ (initial_dead k))%I.

  Definition complete k := release (reply_id (outcome k)) None (final k).
  Definition closed k :=
    (facts (released k) ∗ root γ EvalScene.global_id ∗
      store (released k) (complete k) base None ∗
      retired_facts γ (initial_dead k) ∗ retired_facts γ (later k))%I.

  (* Sweep once at the C return. The raised case still has an occupied
     indicator. Its traceback is among the surviving edges. *)
  Theorem observe k :
    facts pool -∗ root γ EvalScene.global_id -∗ reply pool base (outcome k) (final k)
      ==∗ protected k.
  Proof.
    iIntros "Hfacts Hg Hr".
    iMod (sweep_returned γ η pool (final k) base (outcome k)
      with "Hfacts Hr") as "(Hfacts & Hr & Hd)".
    iEval (rewrite balance) in "Hfacts Hr Hd". iModIntro. by iFrame.
  Qed.

  Theorem take_if_raised k : protected k ==∗ caller k.
  Proof.
    iIntros "(Hfacts & Hg & Hr & Hd)".
    iMod (capture γ (held k) η base (outcome k) (final k) with "Hr") as "[Hx Hw]".
    iModIntro. by iFrame.
  Qed.

  Theorem release_reply k : caller k ==∗ closed k.
  Proof.
    iIntros "(Hfacts & Hg & Hx & Hw & Hd)".
    iMod (close_returned γ η release (held k) (final k) base
      (Returned (reply_id (outcome k))) with "Hfacts [Hx Hw]") as "(Hfacts & Hw & Hlast)";
      first by iSplitL "Hx".
    iModIntro. by iFrame.
  Qed.

  Lemma reclaimed k x d :
    later k !! x = Some d -> closed k -∗ closed k ∗ retired γ x.
  Proof.
    iIntros (Hmember) "(Hfacts & Hg & Hw & Hfirst & #Hlast)".
    iSplitL; first by rewrite /closed; iFrame.
    by iApply (retired_member _ _ _ _ Hmember with "Hlast").
  Qed.

  Lemma code_and_name k :
    later k !! code_id = Some code_record -> later k !! path_id = Some (record []) ->
    closed k -∗ closed k ∗ retired γ code_id ∗ retired γ path_id.
  Proof.
    iIntros (Hco Hname) "H".
    iDestruct (reclaimed _ _ _ Hco with "H") as "[H $]".
    by iApply (reclaimed _ _ _ Hname with "H").
  Qed.

  Theorem close_alias :
    caller SameCode ==∗ closed SameCode ∗ retired γ code_id ∗ retired γ path_id.
  Proof.
    destruct direct as (_ & _ & Hco & Hname).
    iIntros "H". iMod (release_reply with "H") as "H".
    iModIntro. by iApply (code_and_name _ Hco Hname with "H").
  Qed.

  (* Only the exception reference is consumed by the caller. Its
     traceback, the frame and both compiler records become unreachable
     together. The original globals reference remains in closed. *)
  Theorem close_error :
    caller BodyError ==∗ closed BodyError ∗ retired γ EvalScene.body_error ∗
      retired γ traceback_id ∗ retired γ frame_id ∗ retired γ code_id ∗ retired γ path_id.
  Proof.
    destruct via_traceback as (_ & _ & _ & _ & _ & Herr & Htrace & Hframe & Hco & Hname).
    iIntros "H". iMod (release_reply with "H") as "H". iModIntro.
    iDestruct (reclaimed _ _ _ Herr with "H") as "[H $]".
    iDestruct (reclaimed _ _ _ Htrace with "H") as "[H $]".
    iDestruct (reclaimed _ _ _ Hframe with "H") as "[H $]".
    by iApply (code_and_name _ Hco Hname with "H").
  Qed.
End Example.
