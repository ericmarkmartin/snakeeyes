From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionRuns ExpressionProgress.

Section Effect.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation machine := (expression_machine api table inputs).
  Local Notation start code := (Evaluating [] code).

  Definition segment_effect code : effect W (datum Id) Id :=
    λ w out after, ∃ k, nsteps (Λ:=machine) k ([start code],(w,None)) []
        ([Complete out],(after,pending out)).

  Lemma segment_possible code w (post : expression_result Id -> W -> Prop) :
    stack_return api table inputs Possible code [] w post <->
      ∃ r t, segment_effect code w r t ∧ post r t.
  Proof.
    rewrite (stack_observation _ _ _ Possible code [] w (λ r σ, post r σ.1)).
    split.
    - intros (k & r & [t err] & Hrun & Hpost). exists r, t. split; last done.
      have Herr := proj1 (expression_exit_steps _ _ _ _ _ _ _ _ _ Hrun).
      cbn in Herr. subst err. by exists k.
    - intros (r & t & (k & Hrun) & Hpost). by exists k, r, (t,pending r).
  Qed.

  (* A universal claim rules out stuck prefixes as well as describing
     completed runs. Existence of one possible result is insufficient. *)
  Lemma segment_required code w (post : expression_result Id -> W -> Prop) :
    stack_return api table inputs Required code [] w post <->
    adequate (Λ:=machine) NotStuck (start code) (w,None) (λ r σ, post r σ.1).
  Proof. apply (stack_observation _ _ _ Required code [] w (λ r σ, post r σ.1)). Qed.
End Effect.
