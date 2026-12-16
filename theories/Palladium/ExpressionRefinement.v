From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Lockstep FrameExecution
  Expression ExpressionEffects ExpressionMachine ExpressionOwnership ExpressionTyping
  ExpressionFrame ExpressionEntry ExpressionDispatch ExpressionBody.

Section Consequence.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation side := (expression_sequence api table inputs).
  Local Notation typed := (expression_typed api table inputs γ heap policy).
  Local Notation steps := (language.nsteps (Λ := expression_machine api table inputs)).

  (* The continuation may use the actual trace from the entry point.
     This permits strengthening the postcondition on reachable exits
     without changing any ownership or callback premise. *)
  Theorem type_reachable (post post' : expression_result Id -> W -> Prop) stack code w :
    typed post stack code w ->
    (∀ out after k, post out after ->
      steps k ([Evaluating stack code],(w,None)) [] ([Complete out],(after,pending out)) ->
      post' out after) ->
    typed post' stack code w.
  Proof.
    induction 1 as [v w Hr|stack op code w Hsupport Hnext IH Hfailed]; intros Hpost.
    - constructor. apply (Hpost _ _ 1 Hr). apply (sequential_more side).
      do 2 eexists. split; [apply ReturnStep|constructor].
    - constructor; first done.
      + intros v after Ha. apply (IH v after Ha). intros out final k Hr Hrun.
        apply (Hpost _ _ (S k) Hr). apply (sequential_more side).
        do 2 eexists. split; [exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha)|exact Hrun].
      + intros e after Ha. apply (Hpost _ _ 1 (Hfailed e after Ha)). apply (sequential_more side).
        do 2 eexists. split; [exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha)|constructor].
  Qed.

  Corollary type_consequence (post post' : expression_result Id -> W -> Prop) stack code w :
    typed post stack code w ->
    (∀ out after, post out after -> post' out after) ->
    typed post' stack code w.
  Proof. intros Htyped Hpost. eapply type_reachable; [exact Htyped|by intros; apply Hpost]. Qed.
End Consequence.

Section ActualFrame.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation ready := (frame_ready api body γ heap extra).

  (* The callee proved against any abstract object-valued action can
     also provide the concrete transition relation of its own machine.
     An external specification may be more permissive than this one. *)
  Lemma frame_ready_execution xs w action :
    ready xs w action -> ready xs w (frame_execution body api xs).
  Proof.
    intros (code & Hlower & Hlive & Htyped). exists code. split; first done. split; first done.
    eapply type_reachable; first exact Htyped. intros r after k (out & -> & _) Hsteps.
    exists out. split; first done. exists code, k. split; first done.
    by destruct out.
  Qed.

  Context {Frame Native : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Variable δ : gname.
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  Theorem frame_execution_spec (action : positional W Id Id) :
    (∀ f xs w, resolve m f xs w = target ->
      ready xs w (action f xs) ∧ enter m target f xs = frame_execution body api xs) ->
    ⊢ body_spec m runtime (root γ) target (frame_entry api body δ).
  Proof.
    intros Hentry. apply frame_body_spec. intros f xs w Htarget.
    destruct (Hentry _ _ _ Htarget) as [Hr ->]. by eapply frame_ready_execution.
  Qed.
End ActualFrame.
