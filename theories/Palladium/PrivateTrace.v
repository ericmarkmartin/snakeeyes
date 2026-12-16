From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Interop CallStack CallExecution Participants NativeExamples
  NativeStack.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution Expression ExpressionFrame
  FrameControl FrameProjection StackWP StackRuns PrivateCallbacks.

Section Runs.
  Context `{EqDecision Name} {W Id Frame Aux : Type}.
  Variable record_call : Id -> list Id -> Aux -> Aux.
  Variable fallback : positional W Id Id.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Local Notation high := (mixed choose (frame_participant api bodies) (callbacks fallback)).
  Local Notation low := (logging_program record_call fallback choose api bodies).
  Local Notation runs p := (nsteps (Λ:=stack_language p)).

  (* Preserve the public behavior and exact prefix length at arbitrary
     stack depth. The record itself is hidden from the old program. *)
  Theorem logging_steps n q w s e q' u e' :
    runs high n ([q],(w,e)) [] ([q'],(u,e')) <->
    ∃ t, runs low n ([q],((w,s),e)) [] ([q'],((u,t),e')).
  Proof.
    induction n as [|n IH] in q,w,s,e |- *.
    - split.
      + inversion 1; subst. exists s. constructor.
      + intros [t H]. inversion H; subst. constructor.
    - rewrite (sequential_more (stack_sequence high)).
      split.
      + intros (p & [v err] & Hmove & Hrun).
        destruct (proj1 (IH p v (record_control record_call q s) err) Hrun) as [t H].
        exists t. apply (sequential_more (stack_sequence low)).
        exists p, ((v,record_control record_call q s),err). split; last done.
        by apply logging_step.
      + intros [t H]. apply (sequential_more (stack_sequence low)) in H
          as (p & [[v k] err] & Hmove & Hrun).
        apply logging_step in Hmove as [Hmove _].
        exists p, (v,err). split; first done. apply (IH p v k err). by exists t.
  Qed.

  Corollary logging_termination q w s e out u :
    stack_terminates high q (w,e) out u <->
    ∃ t, stack_terminates low q ((w,s),e) out (u,t).
  Proof.
    split.
    - intros [n H]. apply (logging_steps n _ _ s) in H as [t H]. by exists t, n.
    - intros (t & n & H). exists n. apply (logging_steps n _ _ s). by exists t.
  Qed.

  Corollary logging_calls f xs w s out u :
    call (stack_semantics high) f xs w out u <->
    ∃ t, call (stack_semantics low) f xs (w,s) out (u,t).
  Proof.
    rewrite -call_termination (logging_termination _ _ s).
    by setoid_rewrite call_termination.
  Qed.

  Lemma logging_projects :
    projects_calls fst (λ _, True) (call (stack_semantics high)) (call (stack_semantics low)).
  Proof.
    intros f xs [w s] r [u t] H _. split; last done.
    apply (logging_calls _ _ _ s). by exists t.
  Qed.
End Runs.
