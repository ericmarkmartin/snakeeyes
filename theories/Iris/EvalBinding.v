From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Evaluation EvalStages.
From SnakeEyes.Iris Require Import Contract GuardedUnary Evaluation.

Section Binding.
  Context {Σ : gFunctors} {W A O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : H -> environment O -> iProp Σ.
  Local Notation call := (guarded_unary runtime input).
  Local Notation arguments m := (λ w env,valid m w env Evaluation.empty).

  Definition spec (p : profile W A O E) condition := call condition (evaluate p).

  (* This is the original valid-input requirement, including the
     zero-free-variable check and any locals mapping supplied. *)
  Theorem projection (m : evaluator W A O E) entry :
    eval_spec m runtime input entry ⊣⊢
      spec (EvalStages.project m) (arguments m) entry.
  Proof.
    iApply (GuardedUnary.equiv runtime input (arguments m) (eval_code m)
      (evaluate (EvalStages.project m)) entry). intros w env _ r t. symmetry. apply EvalStages.exact.
  Qed.

  Theorem refine (p q : profile W A O E) (valid required : W -> environment O -> Prop) entry :
    compatible p q ->
    (∀ w env,required w env -> valid w env) ->
    spec p valid entry -∗ spec q required entry.
  Proof.
    intros Hcompat Hvalid.
    iApply (GuardedUnary.refine runtime input valid required (evaluate p)
      (evaluate q) entry Hvalid). intros w env _. apply (EvalStages.refine p q env Hcompat).
  Qed.
End Binding.
