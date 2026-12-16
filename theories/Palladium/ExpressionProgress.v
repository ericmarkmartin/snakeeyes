From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Lockstep FrameExecution
  Expression ExpressionEval ExpressionMachine ExpressionRuns.

(* Counts are for the straight-line machine. Each runtime effect,
   including a reentrant one, is one abstract transition. A concrete
   implementation still needs its own argument about termination. *)
Definition expression_budget {Id} (p : expression_process Id) :=
  match p with Evaluating _ code => S (length code) | Complete _ => 0 end.

Section Bounds.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation side := (expression_sequence api table inputs).
  Local Notation lang := (expression_machine api table inputs).
  Local Notation move := (expression_step api table inputs).
  Local Notation steps := (nsteps (Λ := lang)).
  Local Notation safe := (adequate (Λ := lang) NotStuck).
  Local Notation observes := (expression_observation api table inputs).

  Lemma expression_decreases p σ q τ :
    move p σ q τ -> expression_budget q < expression_budget p.
  Proof. destruct 1 as [stack op code w [v|e] after Ha|v w]; simpl; lia. Qed.

  (* Even malformed programs have bounded prefixes. Safety is needed
     separately to exclude a stuck final configuration. *)
  Theorem expression_prefix p σ k κ ρ :
    steps k ([p],σ) κ ρ -> k <= expression_budget p.
  Proof.
    remember ([p],σ) as start. intros Hrun. revert p σ Heqstart.
    induction Hrun as [initial|k initial mid final obs rest Hstep _ IH]; intros p σ ->; first lia.
    destruct (sequential_step side _ _ _ _ Hstep) as (q & τ & -> & _ & Hmove).
    have Hdec := expression_decreases _ _ _ _ Hmove.
    specialize (IH q τ eq_refl). lia.
  Qed.

  Lemma expression_complete_steps r σ k out τ :
    steps k ([Complete r],σ) [] ([Complete out],τ) ->
    k = 0 ∧ r = out ∧ σ = τ.
  Proof.
    destruct k; first by inversion 1.
    rewrite (sequential_more side). intros (q & υ & Hmove & _).
    have Hdec := expression_decreases _ _ _ _ Hmove. simpl in Hdec. lia.
  Qed.

  Theorem expression_exit_steps stack code w k out τ :
    steps k ([Evaluating stack code],(w,None)) [] ([Complete out],τ) ->
    τ.2 = pending out ∧
    match out with
    | Returned _ => k = S (length code)
    | Raised _ => 1 <= k <= length code
    end.
  Proof.
    induction code as [|op code IH] in stack, w, k |- *;
      destruct k as [|k]; try by inversion 1.
    - rewrite (sequential_more side). intros (q & υ & Hmove & Hrest).
      change (move (Evaluating stack []) (w,None) q υ) in Hmove.
      inversion Hmove; subst.
      by apply expression_complete_steps in Hrest as [-> [<- <-]].
    - rewrite (sequential_more side). intros (q & υ & Hmove & Hrest).
      apply invoke_step in Hmove as ([v|e] & after & Ha & -> & ->).
      + specialize (IH _ _ _ Hrest) as [Hpending Hn]. split; first done.
        destruct out; simpl; lia.
      + apply expression_complete_steps in Hrest as [-> [<- <-]]. simpl. split; [done|lia].
  Qed.

  (* A universal proof supplies a concrete finite trace as well as
     covering every possible outcome. No deterministic choice of
     callback results is required. *)
  Theorem expression_witness stack code w post :
    safe (Evaluating stack code) (w,None) post ->
    ∃ k out τ, steps k ([Evaluating stack code],(w,None)) [] ([Complete out],τ) ∧ post out τ.
  Proof.
    change (observes Required (Evaluating stack code) (w,None) post ->
      observes Possible (Evaluating stack code) (w,None) post).
    induction code as [|op code IH] in stack, w |- *.
    - by rewrite !expression_return.
    - rewrite !expression_invoke. intros [(r & after & Ha) Hnext].
      exists r, after. split; first done.
      specialize (Hnext r after Ha). destruct r; [by apply IH|done].
  Qed.
End Bounds.
