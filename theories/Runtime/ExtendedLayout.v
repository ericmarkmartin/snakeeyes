From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation
  FrameScopes EvalProgram ExtendedProgram ExtendedSurface EvalScene ExtendedScene ExtendedTrace.

(* Distinct code layouts exercise both entry points of one interpreter.
   Ordinary evaluation accepts a second code object without free variables. *)
Definition plain_code := 11.
Definition plain_env := Env plain_code global_id None.
Definition shape_of (_ : scene) x :=
  if Nat.eqb x code_id then Some (Shape 3 1)
  else if Nat.eqb x plain_code then Some (Shape 0 0) else None.
Definition dictionary (_ : scene) x := x = global_id ∨ x = kw_defaults.
Definition mapping (_ : scene) x := x = global_id.
Definition cells_at (_ : scene) x n := x = cells ∧ n = 1.

Section Interpreter.
  Variable sc : scopes scene unit nat nat.
  Definition model :=
    ExtendedSurface.model services sc shape_of dictionary mapping cells_at.

  Lemma accepts s k : valid model s env (params k).
  Proof.
    split; first by left. split; first done. split; first by right.
    exists (Shape 3 1). split; first done. split; [by repeat constructor|done].
  Qed.

  Lemma ordinary_valid s : valid model s plain_env Evaluation.empty.
  Proof. split; first by left. split; first done. split; first done. by exists (Shape 0 0). Qed.

  Lemma requires_closure s :
    ¬ valid model s env Evaluation.empty.
  Proof.
    intros (_ & _ & _ & layout & Hcode & _ & Hcells).
    change (Some (Shape 3 1) = Some layout) in Hcode. by injection Hcode as <-.
  Qed.

  Theorem exit k out t :
    eval_extended model env (params k) (initial k) out t ↔ out = result k ∧ t = final k.
  Proof.
    rewrite (ExtendedSurface.run_ok services sc shape_of dictionary mapping cells_at
      env (params k) (initial k) out t). by rewrite (schedule k).
  Qed.
End Interpreter.

Definition plain_trace :=
  [Lookup global_id;Construct (Constructor plain_code global_id ambient None None None);
   Prepare (function_id,global_id,VectorArgs [] [],None);Dispatch;Release function_id None None].

Lemma ordinary_run :
  EvalProgram.run (ExtendedProgram.ordinary services) plain_env (initial Aliases) =
  (Returned value,Scene Aliases None plain_trace).
Proof. by vm_compute. Qed.
