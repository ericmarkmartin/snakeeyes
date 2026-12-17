From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text FrameScopes ExpressionRun ExpressionSurface.
From SnakeEyes.Iris Require Import Contract Ownership Publication Loan ScalarLoan PrivateReply
  Realization ExpressionClient ExpressionProgram ExpressionExport.

Section Services.
  Context {S A T : Type} `{Countable Id}.
  Variable svc : services S A Id T.
  Variable sc : scopes S A Id Id.
  Local Notation valid := (valid_defaults (engine svc sc)).
  Local Notation public := (ExpressionRun.project (model svc sc)).
  Hypothesis Hfit : matches svc sc.
  Hypothesis Hfields : certified svc sc.

  Section Equivalence.
    Context {Σ : gFunctors} {Str Hand : Type}.
    Variable runtime : S -> option Id -> iProp Σ.
    Variable bytes : Str -> text -> iProp Σ.
    Variable receiver : Hand -> Id -> iProp Σ.
    Variable entry : binding Σ (Str * Str * Hand) (api_result Id Id).

    Theorem equivalence :
      spec public valid runtime bytes receiver entry ⊣⊢
      spec (stages svc) valid runtime bytes receiver entry.
    Proof.
      iSplit; iApply ExpressionClient.refine;
        [exact (backward svc sc Hfit)|exact (forward svc sc Hfit Hfields)].
    Qed.
  End Equivalence.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (private_roots γ pool η).
  Local Notation c := (selected svc).
  Local Notation e := (evaluator_ops svc).
  Definition logical := ExpressionExport.logical c e pool γ η.

  Theorem logical_ok : ExpressionProgram.supported c e pool ->
    ⊢ spec public valid current (logical_handle scalar) (logical_handle hold) logical.
  Proof.
    intros Hsafe. rewrite equivalence. exact (ExpressionExport.logical_ok c e pool γ η valid Hsafe).
  Qed.

  Lemma realize : realizable logical.
  Proof. exact (ExpressionExport.realize_logical c e pool γ η). Qed.
End Services.
