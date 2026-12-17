From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns ExpressionExact ExpressionContext
  FrameSteps CallAgreement.

(* Use a source summary as a proof rule on the original lowering.
   In particular no temporary is removed early. Discovering equal
   abstract observations does not prove that an implementation can
   safely erase a root or execute the summary's code in its place. *)
Section Reuse.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable invoke : positional W Id Id.
  Hypothesis Hcalls : ∀ f xs w r t, invoke f xs w r t <-> call_object api f xs w r t.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation machine := (expression_machine (replace_calls api invoke) table locals.*2).
  Variable source summary : Expr.expression Name.
  Variable code : list instruction.
  Variable w : W.
  Hypothesis Hlower : lower_return (frame_layout table locals) (Expr.Return source) = Some code.
  Hypothesis Hequiv : Site.equivalent api table locals source summary w.

  Theorem summary_safety post :
    adequate (Λ := machine) NotStuck (Evaluating [] code) (w,None) post <->
    evaluate_return api table locals Required (Expr.Return summary) w
      (λ out t, post out (t,pending out)).
  Proof.
    rewrite (call_safe_iff api invoke Hcalls) -(lower_return_safe _ _ _ _ _ Hlower).
    exact ((proj1 (Site.as_return _ _ _ _ _ _)) Hequiv Required _).
  Qed.

  Theorem summary_execution out final :
    (∃ n, nsteps (Λ := machine) n ([Evaluating [] code],(w,None)) [] ([Complete out],final)) <->
    evaluate_return api table locals Possible (Expr.Return summary) w
      (λ r t, r = out ∧ (t,pending r) = final).
  Proof.
    rewrite -(proj1 (Site.as_return _ _ _ _ _ _) Hequiv)
      (lower_return_possible _ _ _ _ _ Hlower).
    split; intros (n & Hrun); exists n; by apply (call_steps_iff api invoke Hcalls).
  Qed.
End Reuse.

Section Exact.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation at_source := (expression_at api table locals).

  Lemma summary_exact e e' w r t :
    Site.equivalent api table locals e e' w ->
    at_source e' w r t -> at_source e w r t.
  Proof. intros H He mode k fail. by rewrite H He. Qed.
End Exact.
