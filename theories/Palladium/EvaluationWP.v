From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods Interop Realization.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP
  EvaluationEntry EvaluationFrame EvaluationCode.

Section Execution.
  Context {W A Id Frame Native C K H : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable δ : gname.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation active := (active_loans path hold).
  Local Notation shared := (physical δ runtime).
  Local Notation stack := (stack_sequence p).
  Local Notation start a := (Dispatching (path_function (path a)) (path_values (path a)) []).
  Local Notation enter := (activation_binding path (stack_call p δ)).

  Lemma wp_activation a w :
    activation_selected path m a w ->
    activation_spec engine path m shared hold enter -∗
    active a -∗ shared w None -∗
    stack_wp p δ (start a) (λ out, ∃ t, ⌜eval_frame engine a w out t⌝ ∗
      (active a ∗ success_refs hold out) ∗ shared t (pending out))%I.
  Proof.
    iIntros (Hselected) "#H Hactive Hw".
    iPoseProof ("H" $! a w with "[//] Hactive Hw") as "Hrun".
    iApply ("Hrun" $! []). iIntros (out) "Hr".
    iDestruct "Hr" as (t Heval) "[Hrefs [Ht Hw]]".
    iApply (wp_finish p δ t with "Ht"). iIntros "Ht". iExists t. by iFrame.
  Qed.

  Variable lease : Id -> A -> iProp Σ.
  Variable input : H -> environment Id -> iProp Σ.

  (* Realize setup and cleanup as logical updates around the actual
     stack execution. This stronger theorem requires a known successful
     setup and a realizable cleanup. The general contract admits other
     implementations, including effectful teardown. *)
  Theorem wp_evaluation load finish h env fn a w :
    valid engine w env empty ->
    (∀ Φ, run load h Φ ==∗ Φ (Returned (fn,a))) ->
    realizable finish ->
    setup_spec engine path m shared hold lease input load -∗
    activation_spec engine path m shared hold enter -∗
    finish_spec engine path shared hold lease finish -∗
    input h env -∗ shared w None -∗
    stack_wp p δ (start a) (λ out, ∃ t, ⌜eval_code engine env w out t⌝ ∗
      (input h env ∗ success_refs hold out) ∗ shared t (pending out))%I.
  Proof.
    iIntros (Hvalid Hload Hfinish) "Hinit Henter Hdrop Henv Hw".
    iPoseProof (run_evaluation engine path m shared hold lease input load enter finish
      h env w Hvalid with "Hinit Henter Hdrop Henv Hw") as "H".
    iApply (sequential_update stack δ).
    iMod (Hload with "H") as "H". iModIntro.
    iApply ("H" $! []). iIntros (out) "Hr".
    iApply (sequential_update stack δ).
    iMod (Hfinish with "Hr") as (v) "Hr".
    iDestruct "Hr" as (t Heval) "[Hrefs [Ht Hw]]". iModIntro.
    iApply (wp_finish p δ t with "Ht"). iIntros "Ht". iExists t. by iFrame.
  Qed.
End Execution.
