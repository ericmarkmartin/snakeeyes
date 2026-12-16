From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution
  Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution Expression ExpressionMachine
  ExpressionEffects ExpressionOwnership ExpressionBoundary ExpressionFrame ExpressionEntry
  FrameControl FrameSteps FrameOpenTyping FrameExpression FrameBody FrameStackRuns.

Section Reachable.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation side := (expression_sequence api table inputs).
  Local Notation typed := (frame_typed api table inputs γ heap policy).
  Local Notation steps := (nsteps (Λ := expression_machine api table inputs)).

  (* Strengthen refinements only on reachable exits. A nested call
     that never returns contributes no spurious success or exception. *)
  Lemma frame_reachable (post post' : expression_result Id -> W -> Prop) stack code w :
    typed post stack code w ->
    (∀ out after k, post out after ->
      steps k ([Evaluating stack code],(w,None)) [] ([Complete out],(after,pending out)) ->
      post' out after) ->
    typed post' stack code w.
  Proof.
    induction 1 as [v w Hv|stack op code w Hsupport _ IH Herror]; intros Hpost.
    - constructor. apply (Hpost _ _ 1 Hv). apply (sequential_more side).
      do 2 eexists. split; [apply ReturnStep|constructor].
    - constructor; first done.
      + intros v after Ha. apply (IH v after Ha). intros out final k Hr Hrun.
        apply (Hpost _ _ (S k) Hr). apply (sequential_more side).
        do 2 eexists. split; [exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha)|exact Hrun].
      + intros e after Ha. apply (Hpost _ _ 1 (Herror e after Ha)). apply (sequential_more side).
        do 2 eexists. split; [exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha)|constructor].
  Qed.
End Reachable.

Definition object_exit {W Id} (r : expression_result Id) (_ : W) :=
  match r with Returned v => ∃ x, v = ObjectValue x | Raised _ => True end.

Section Source.
  Context `{EqDecision Name} {W Frame Native : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  (* A named source proof plus executable lowering. Only object-valued
     returns cross a Python call boundary. Scalar computations can be
     used internally and can still return from standalone expressions. *)
  Definition source_ready (body : expression_body Name Id) xs w :=
    (∃ code, lower_frame body xs = Some code) ∧
    Forall (live (heap w)) (body_roots body) ∧
    match body_statement body with
    | Expr.Return e =>
        open_expression api (body_pool body) (body_locals body xs) γ heap
          (private_roots extra) e [] w (λ v _, ∃ x, v = ObjectValue x) (λ _ _, True)
    end.

  Lemma frame_from_expression (m : call_semantics W Id Id Frame Native) key f xs w :
    source_ready (bodies key) xs w ->
    (∀ out after, frame_execution (bodies key) api xs w out after ->
      enter m (PythonFrame key) f xs w out after) ->
    stack_frame_ready api bodies m γ heap extra key f xs w.
  Proof.
    intros ((code & Hlower) & Hroots & Hchecked) Hentry.
    exists code. split; first done. split; first done.
    destruct (lower_frame_valid _ _ _ Hlower) as (_ & _ & _ & Hinputs & Hcode).
    eapply frame_reachable with (post := object_exit).
    - rewrite -Hinputs. destruct (body_statement (bodies key)) as [e].
      by apply (open_return _ _ _ _ _ _ e _ _ object_exit Hcode).
    - intros r after k Hr Hrun.
      destruct r as [v|e].
      + destruct Hr as [x ->]. exists (Returned x). split; first done.
        apply Hentry. by exists code, k.
      + exists (Raised e). split; first done. apply Hentry. by exists code, k.
  Qed.
End Source.

Section Mixed.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation effective := (replace_calls api (call m)).

  (* Instantiating the stack's own semantics discharges the external
     entry premise. The proof of each expression is still open over
     the implementations of the callees. *)
  Theorem source_on_stack γ heap extra key f xs w :
    source_ready effective γ heap extra (bodies key) xs w ->
    stack_frame_ready (Σ := Σ) effective bodies m γ heap extra key f xs w.
  Proof.
    intros Hsource. apply frame_from_expression; first done.
    intros out after Hrun. by apply executed_python.
  Qed.
End Mixed.
