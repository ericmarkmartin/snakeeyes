From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionEntry ExpressionOwnership ExpressionBoundary FrameControl
  FrameSteps FrameOperands FrameOpenTyping FrameStackRuns FrameBody FrameResults.

(* A shared stack supplies the progress and ownership proof for every
   actual request. Changing that implementation can remove results,
   so a proof of safety only needs inclusion of its completed calls. *)
Section Redirect.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable original implementation : positional W Id Id.
  Hypothesis Hrefines : ∀ f xs w out t,
    implementation f xs w out t -> original f xs w out t.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation old := (replace_calls api original).
  Local Notation new := (replace_calls api implementation).

  Lemma redirected_step op stack w r t :
    instruction_effect new table inputs op stack w r t ->
    instruction_effect old table inputs op stack w r t.
  Proof.
    destruct op as [| | | | |n| | |]; try done.
    rewrite !request_effect. destruct (decode_request n stack) as [[[f xs] rest]|]; last done.
    rewrite !lift_value_exact. intros (out & Hr & ->).
    exists out. split; last done. by apply Hrefines.
  Qed.

  Lemma redirected_support stack op w :
    frame_support old table inputs γ heap policy stack op w ->
    frame_support new table inputs γ heap policy stack op w.
  Proof.
    intros [Hold|Hrequest]; last by right.
    destruct op as [| | | | |n| | |]; try by left.
    destruct (decode_request n stack) as [[[f xs] rest]|] eqn:Hd.
    - apply decoded_operands in Hd as [-> ->]. right. by exists f,xs,rest.
    - left. rewrite request_effect Hd. by rewrite request_effect Hd in Hold.
  Qed.

  Lemma redirected_typed post stack ops w :
    frame_typed old table inputs γ heap policy post stack ops w ->
    frame_typed new table inputs γ heap policy post stack ops w.
  Proof.
    induction 1 as [v w Hpost|stack op code w Hsupport _ IH Herror].
    - by constructor.
    - constructor; first by apply redirected_support.
      + intros v t Hr. apply IH. by apply redirected_step.
      + intros e t Hr. apply Herror. by apply redirected_step.
  Qed.
End Redirect.

Section Caller.
  Context `{EqDecision Name} {W Source Tag Frame Native C K : Type}
    `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable original : call_semantics W Id Id Source Tag.
  Variable source : Source -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable target : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation actual := (stack_semantics (mixed choose (frame_participant api target) native)).
  Local Notation effective m := (replace_calls api (call m)).

  (* The unchanged body can live under another registry key, even in
     a differently typed registry. Recover the new exact postcondition
     from its reachable exits, without assuming the converse refinement. *)
  Theorem redirect_caller key label f xs w :
    (∀ g ys v out t, call actual g ys v out t -> call original g ys v out t) ->
    target label = source key ->
    stack_frame_ready (effective original) source original γ heap extra key f xs w ->
    stack_frame_ready (Σ:=Σ) (effective actual) target actual γ heap extra label f xs w.
  Proof.
    intros Hsub Hbody (ops & Hlower & Hlive & Htyped).
    rewrite -Hbody in Hlower,Hlive,Htyped.
    exists ops. split; first done. split; first done.
    eapply frame_reachable.
    - exact (redirected_typed api _ _ Hsub _ _ _ _ _ _ _ _ _ Htyped).
    - intros r t n (out & -> & _) Hrun. exists out. split; first done.
      apply (executed_python choose api target native).
      exists ops,n. split; first done. by destruct out.
  Qed.
End Caller.
