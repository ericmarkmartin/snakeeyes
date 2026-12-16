From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Lockstep FrameExecution SequentialSafety
  Expression ExpressionEval ExpressionMachine ExpressionLower ExpressionCompiler.

(* Terminal observations include the final world and pending error.
   The compiler preserves both witnesses of individual behaviors
   and universal safety, so a blocked call cannot pass vacuously. *)
Section Machine.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation side := (expression_sequence api table inputs).
  Local Notation lang := (expression_machine api table inputs).
  Local Notation move := (expression_step api table inputs).
  Local Notation action := (instruction_effect api table inputs).
  Local Notation state := (machine_state W Id).
  Local Notation answer := (expression_result Id).
  Implicit Types (p : expression_process Id) (σ : state)
    (post : answer -> state -> Prop) (mode : observation).

  Definition expression_observation mode p σ post :=
    match mode with
    | Possible => ∃ k out τ, nsteps (Λ := lang) k ([p],σ) [] ([Complete out],τ) ∧ post out τ
    | Required => adequate (Λ := lang) NotStuck p σ post
    end.

  Lemma expression_complete mode out σ post :
    expression_observation mode (Complete out) σ post <-> post out σ.
  Proof.
    destruct mode; last apply (sequential_value_safe side). split.
    - intros ([|k] & r & τ & Hrun & Hpost); first by inversion Hrun; subst.
      apply (sequential_more side) in Hrun as (u & υ & Hbad & _).
      change (move (Complete out) σ u υ) in Hbad. inversion Hbad.
    - intros Hpost. exists 0, out, σ. split; [constructor|done].
  Qed.

  Lemma observe_machine_step mode stack code w post :
    expression_observation mode (Evaluating stack code) (w,None) post <->
    match mode with
    | Possible => ∃ q τ, move (Evaluating stack code) (w,None) q τ ∧
        expression_observation mode q τ post
    | Required => (∃ q τ, move (Evaluating stack code) (w,None) q τ) ∧
        ∀ q τ, move (Evaluating stack code) (w,None) q τ ->
          expression_observation mode q τ post
    end.
  Proof.
    destruct mode; last by apply (sequential_advance_safe side). split.
    - intros ([|k] & out & τ & Hrun & Hout); first by inversion Hrun.
      apply (sequential_more side) in Hrun as (q & υ & Hmove & Hrest).
      exists q, υ. split; first done. by exists k, out, τ.
    - intros (q & υ & Hmove & k & out & τ & Hrest & Hout).
      exists (S k), out, τ. split; last done.
      apply (sequential_more side). by exists q, υ.
  Qed.

  Lemma expression_return mode stack w post :
    expression_observation mode (Evaluating stack []) (w,None) post <->
      match stack with [v] => post (Returned v) (w,None) | _ => False end.
  Proof.
    rewrite observe_machine_step. destruct mode; split.
    - intros (q & τ & Hstep & Hpost). inversion Hstep; subst.
      by apply expression_complete in Hpost.
    - destruct stack as [|v [|u stack]]; try done. intros Hpost.
      do 2 eexists. split; [constructor|by apply expression_complete].
    - intros [(q & τ & Hstep) Hnext]. inversion Hstep; subst.
      apply (proj1 (expression_complete Required _ _ _)). by apply Hnext; constructor.
    - destruct stack as [|v [|u stack]]; try done. intros Hpost. split.
      + do 2 eexists. constructor.
      + intros q τ Hstep. inversion Hstep; subst. by apply expression_complete.
  Qed.

  Lemma expression_invoke mode stack op code w post :
    expression_observation mode (Evaluating stack (op :: code)) (w,None) post <->
      observe_effect mode (action op stack) w
        (λ v mid, expression_observation mode
          (Evaluating (v :: drop (arity op) stack) code) (mid,None) post)
        (λ e mid, post (Raised e) (mid,Some e)).
  Proof.
    have Hresume (out : answer) mid :
      expression_observation mode (expression_next stack op code out) (mid,pending out) post <->
        dispatch_exit (λ v after, expression_observation mode
          (Evaluating (v :: drop (arity op) stack) code) (after,None) post)
          (λ e after, post (Raised e) (after,Some e)) out mid.
    { destruct out; [done|apply expression_complete]. }
    rewrite observe_machine_step. destruct mode; split.
    - intros (q & τ & Hstep & Hpost). apply invoke_step in Hstep as (r & mid & Ha & -> & ->).
      exists r, mid. split; first done. by apply Hresume.
    - intros (r & mid & Ha & Hpost). do 2 eexists. split.
      + exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha).
      + by apply Hresume.
    - intros [(q & τ & Hstep) Hnext]. apply invoke_step in Hstep as (r & mid & Ha & _).
      split; first by exists r, mid. intros out after Hcall. apply Hresume.
      by apply Hnext; constructor.
    - intros [(r & mid & Ha) Hnext]. split.
      + do 2 eexists. exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha).
      + intros q τ Hstep. apply invoke_step in Hstep as (out & after & Hcall & -> & ->).
        by apply Hresume, Hnext.
  Qed.

  Theorem stack_observation mode code stack w post :
    stack_return api table inputs mode code stack w (λ r after, post r (after,pending r)) <->
    expression_observation mode (Evaluating stack code) (w,None) post.
  Proof.
    induction code as [|op code IH] in stack, w |- *.
    - by rewrite expression_return; destruct stack as [|v [|u stack]].
    - rewrite expression_invoke. apply observe_continues. intros v mid. apply IH.
  Qed.
End Machine.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable s : Expr.statement Name.
  Variable code : list instruction.
  Hypothesis lowered : lower_return (frame_layout table locals) s = Some code.
  Local Notation lang := (expression_machine api table locals.*2).

  Theorem lower_return_safe w post :
    evaluate_return api table locals Required s w (λ r after, post r (after,pending r)) <->
    adequate (Λ := lang) NotStuck (Evaluating [] code) (w,None) post.
  Proof. rewrite (compile_return _ _ _ _ _ _ _ _ lowered). apply (stack_observation _ _ _ Required). Qed.

  Theorem lower_return_possible w out final :
    evaluate_return api table locals Possible s w
      (λ r after, r = out ∧ (after,pending r) = final) <->
    ∃ k, nsteps (Λ := lang) k ([Evaluating [] code],(w,None)) [] ([Complete out],final).
  Proof.
    rewrite (compile_return _ _ _ _ _ _ _ _ lowered).
    rewrite (stack_observation _ _ _ _ _ _ _ (λ r σ, r = out ∧ σ = final)).
    split.
    - intros (k & answer & σ & Hsteps & -> & ->). by exists k.
    - intros (k & Hsteps). by exists k, out, final.
  Qed.
End Source.
