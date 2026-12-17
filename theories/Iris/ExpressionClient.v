From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text CompilerStages ExpressionRun.
From SnakeEyes.Iris Require Import Contract Effects Loan GuardedUnary.

(* Client handles have two independent text loans and a globals loan.
   The output binding delivers a fresh object or an exception. *)
Section Client.
  Context {Σ : gFunctors} {W O E H S : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable entry : binding Σ (S * S * H) (api_result O E).

  Definition input := pair_resources (pair_resources bytes bytes) receiver.
  Definition admissible w (a : inputs * O) := ready p valid a.1 a.2 w.
  Definition action (a : inputs * O) := execute p a.1 a.2.
  Definition spec := guarded_unary runtime input admissible action entry.

  Theorem run_exact arg a g w out t :
    ready p valid a g w -> effect_at (execute p a g) w out t ->
    spec -∗ input arg (a,g) -∗ runtime w None -∗
    run entry arg (λ r,⌜r = out⌝ ∗ input arg (a,g) ∗ runtime t (pending out)).
  Proof.
    iIntros (Hv Hout) "#Hapi Ha Hw".
    iPoseProof ("Hapi" $! arg (a,g) w with "[//] Ha Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (r) "H".
    iDestruct "H" as (after Hr) "[Ha Hw]". apply Hout in Hr as [-> ->]. by iFrame.
  Qed.
End Client.

Section Refinement.
  Context {Σ : gFunctors} {W O E H S : Type}.
  Variable p q : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable entry : binding Σ (S * S * H) (api_result O E).

  (* The stronger compiler produces only code objects already
     covered by the weaker client's admission condition. *)
  Theorem refine :
    compatible p q -> spec p valid runtime bytes receiver entry -∗
      spec q valid runtime bytes receiver entry.
  Proof.
    intros Hfit. apply GuardedUnary.refine.
    - intros w a Hv co t Hc. apply Hv. exact (make_ok p q Hfit a.1 w (Returned co) t Hc).
    - intros w a _ out t. exact (ExpressionRun.refine p q a.1 a.2 Hfit w out t).
  Qed.
End Refinement.
