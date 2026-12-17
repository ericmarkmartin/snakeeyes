From Stdlib Require Import Setoid.
From iris.program_logic Require Import adequacy language.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Lockstep Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionOwnership ExpressionTyping FrameSteps FrameOperands BlockRefinement.

(* A fast invocation path can leave the entire expression untouched.
   In particular the callee is still evaluated, rooted and held
   throughout every operand evaluation, on success and failure. *)
Section Calls.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable invoke : positional W Id Id.
  Hypothesis Hcalls : ∀ f xs w r t, invoke f xs w r t <-> call_object api f xs w r t.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation fast := (replace_calls api invoke).
  Local Notation run m := (instruction_effect m table inputs).
  Local Notation step m := (expression_step m table inputs).
  Local Notation machine m := (expression_machine m table inputs).
  Local Notation seq m := (expression_sequence m table inputs).

  Lemma call_instruction_agrees op stack w r t :
    run fast op stack w r t <-> run api op stack w r t.
  Proof.
    destruct op as [| | | | |n| | |]; try done.
    rewrite !request_effect. destruct (decode_request n stack) as [[[f xs] rest]|]; last done.
    rewrite !lift_value_exact. cbn [replace_calls call_object]. by setoid_rewrite Hcalls.
  Qed.

  Lemma call_step_agrees p σ q τ : step fast p σ q τ <-> step api p σ q τ.
  Proof.
    split; destruct 1; try constructor; by apply call_instruction_agrees.
  Qed.

  Lemma call_forward : simulates (seq fast) (seq api) eq.
  Proof. intros a s b t c -> H. exists b. split; last done. by apply call_step_agrees. Qed.

  Lemma call_backward : simulates (seq api) (seq fast) eq.
  Proof. intros a s b t c -> H. exists b. split; last done. by apply call_step_agrees. Qed.

  Theorem call_safe_iff p σ post :
    adequate (Λ:=machine fast) NotStuck p σ post <->
    adequate (Λ:=machine api) NotStuck p σ post.
  Proof.
    apply (lockstep_adequacy (seq fast) (seq api) eq); last done.
    - by intros a b ->.
    - exact call_forward.
    - intros a s b t c <- H. exists b. split; last done. by apply call_step_agrees.
  Qed.

  Theorem call_steps_iff p σ n κ q τ :
    language.nsteps (Λ:=machine fast) n ([p],σ) κ ([q],τ) <->
    language.nsteps (Λ:=machine api) n ([p],σ) κ ([q],τ).
  Proof.
    split; intros Hrun.
    - destruct (simulate_steps (seq fast) (seq api) eq p p σ n κ _ call_forward eq_refl Hrun)
        as (a & b & s & [= -> ->] & -> & Hsteps). done.
    - destruct (simulate_steps (seq api) (seq fast) eq p p σ n κ _ call_backward eq_refl Hrun)
        as (a & b & s & [= -> ->] & -> & Hsteps). done.
  Qed.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation typed m := (expression_typed m table inputs γ heap policy post).

  (* Reuse the linear proof for the operation at each actual stack
     and world. This is a rule for a specified invocation relation.
     A concrete native body still needs to implement that relation. *)
  Theorem call_typed_iff stack code w :
    typed fast stack code w <-> typed api stack code w.
  Proof.
    split; induction 1 as [v w Hv|stack op code w Hop _ IH Herror]; try by constructor.
    - constructor.
      + iApply (supports_equivalent with "[]"); last by iApply Hop.
        intros r u. symmetry. apply call_instruction_agrees.
      + intros v t Hr. apply IH. by apply call_instruction_agrees.
      + intros e t Hr. apply Herror. by apply call_instruction_agrees.
    - constructor.
      + iApply (supports_equivalent with "[]"); last by iApply Hop.
        apply call_instruction_agrees.
      + intros v t Hr. apply IH. by apply call_instruction_agrees.
      + intros e t Hr. apply Herror. by apply call_instruction_agrees.
  Qed.
End Calls.

Section Frames.
  Context {W Id : Type} `{EqDecision Name}.
  Variable api : expression_runtime W Id.
  Variable invoke : positional W Id Id.
  Hypothesis Hcalls : ∀ f xs w r t, invoke f xs w r t <-> call_object api f xs w r t.

  Corollary call_frame_iff (body : expression_body Name Id) xs w r t :
    frame_execution body (replace_calls api invoke) xs w r t <->
    frame_execution body api xs w r t.
  Proof.
    split; intros (code & k & Hlower & Hr); exists code,k; split;
      try done; by apply (call_steps_iff api invoke Hcalls).
  Qed.
End Frames.
