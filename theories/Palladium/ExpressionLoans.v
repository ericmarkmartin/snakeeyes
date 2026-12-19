From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionFrame ExpressionOwnership ExpressionFrameRoots ExpressionSafety.

(* A positional frame borrows all of its caller's arguments. Even a
   formal that is never loaded still has to be live when the call
   returns or raises, independently of the client's postcondition. *)
Section Loans.
  Context {W : Type} `{EqDecision Name} `{Countable Id}.
  Variable body : expression_body Name Id.
  Variable api : expression_runtime W Id.
  Variable heap : W -> object_heap Id.
  Local Notation table := (body_pool body).
  Local Notation lang xs := (expression_machine api table (body_inputs xs)).

  Lemma completed_exit xs code w post r after :
    lower_frame body xs = Some code ->
    adequate (Λ := lang xs) NotStuck (Evaluating [] code) (w,None)
      (expression_exit table heap post (body_inputs xs)) ->
    frame_execution body api xs w r after ->
    expression_exit table heap post (body_inputs xs)
       (tagged_exit ObjectValue r) (after,pending r).
  Proof.
    intros Hcode Hsafe (program & k & Hlower & Hsteps).
    rewrite Hcode in Hlower. injection Hlower as <-.
    apply (adequate_result _ _ _ _ Hsafe []).
    apply language.erased_steps_nsteps. by exists k, [].
  Qed.

  Lemma completed_loans xs code w post r after :
    lower_frame body xs = Some code ->
    adequate (Λ := lang xs) NotStuck (Evaluating [] code) (w,None)
      (expression_exit table heap post (body_inputs xs)) ->
    frame_execution body api xs w r after ->
    Forall (live (heap after)) xs.
  Proof.
    intros Hcode Hsafe Hrun.
    destruct (completed_exit _ _ _ _ _ _ Hcode Hsafe Hrun) as (_ & _ & _ & Hlive).
    rewrite body_argument_roots !Forall_app in Hlive. by destruct Hlive as [_ [_ ?]].
  Qed.
End Loans.
