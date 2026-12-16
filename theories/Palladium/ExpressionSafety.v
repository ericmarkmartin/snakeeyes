From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Execution TokenAdequacy SequentialWP
  Expression ExpressionEval ExpressionMachine ExpressionLower ExpressionRuns
  ExpressionOwnership ExpressionTyping ExpressionWP.

(* The statement observed by a caller only refers to the language,
   the heap projection, and a pure postcondition. In particular the
   ghost names and caller's choice of root policy disappear. *)
Section Safety.
  Context {W : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable heap : W -> object_heap Id.
  Variable post : expression_result Id -> W -> Prop.

  Definition expression_exit inputs (out : expression_result Id) (σ : machine_state W Id) :=
    σ.2 = pending out ∧ post out σ.1 ∧ heap_closed (heap σ.1) ∧
    Forall (live (heap σ.1)) (result_roots out ++ input_roots table inputs).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.

  Definition expression_start inputs code w :=
    (|==> ∃ γ (policy : root_policy Σ W Id),
      protected_frame γ heap policy (input_roots table inputs) w None ∗
      ⌜expression_typed api table inputs γ heap policy post [] code w⌝)%I.

  Theorem expression_safe inputs code w :
    (⊢ expression_start inputs code w) ->
    adequate (Λ := expression_machine api table inputs) NotStuck
      (Evaluating [] code) (w,None) (expression_exit inputs).
  Proof.
    intros Hinit. apply (token_adequacy (expression_machine api table inputs) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (expression_sequence api table inputs) δ).
    iMod Hinit as (γ policy) "[Hframe %Htyped]".
    iPoseProof (expression_typed_wp api table inputs γ δ heap policy post [] code w Htyped
      with "Ht Hframe") as "Hrun".
    iModIntro. iApply (sequential_wand with "Hrun"). iIntros (out) "H".
    iDestruct "H" as (after) "(Ht & Hframe & %Hpost)".
    iDestruct (protected_live with "Hframe") as %[Hclosed Hlive].
    iExists (after,pending out). iFrame. by iPureIntro.
  Qed.

  Theorem expression_source_safe `{EqDecision Name} (locals : list (Name * datum Id)) s code w :
    lower_return (frame_layout table locals) s = Some code ->
    (⊢ expression_start locals.*2 code w) ->
    evaluate_return api table locals Required s w
      (λ out after, expression_exit locals.*2 out (after,pending out)).
  Proof.
    intros Hlower Hinit. apply (lower_return_safe _ _ _ _ _ Hlower).
    by apply expression_safe.
  Qed.
End Safety.
