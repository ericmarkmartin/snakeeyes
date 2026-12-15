From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.

Section Arguments.
  Context {Σ : gFunctors} {A B R : Type}.

  Definition reindex_binding (entry : binding Σ A R) (arg : B -> A) : binding Σ B R.
  Proof.
    refine {| run := λ b, run entry (arg b) |}. intros b. apply run_wand.
  Defined.

  Definition dependent_binding (entries : A -> binding Σ A R) : binding Σ A R.
  Proof.
    refine {| run := λ a, run (entries a) a |}. intros a. apply run_wand.
  Defined.

  Definition optional_binding (present : binding Σ A R)
      (absent : binding Σ unit R) : binding Σ (option A) R.
  Proof.
    refine {| run := λ a, match a with
      | Some x => run present x
      | None => run absent tt
      end |}.
    intros [a|]; apply run_wand.
  Defined.
End Arguments.
