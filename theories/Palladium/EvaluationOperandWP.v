From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods Interop Realization.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP
  EvaluationEntry EvaluationFrame EvaluationCode EvaluationVector EvaluationExtended
  EvaluationOperands.

(* A real frame can only return an object or raise. Returning the
   absent result with no error belongs to the caller's setup path. *)
Definition frame_output {Id E} (r : api_result Id E) : api_result (option Id) E :=
  match r with Returned x => Returned (Some x) | Raised e => Raised e end.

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
  Variable lease : Id -> A -> iProp Σ.
  Variable storage : Id -> vector_token Id -> iProp Σ.
  Variable input : H -> environment Id -> parameters Id -> iProp Σ.
  Variable maximum : Z.
  Local Notation shared := (physical δ runtime).
  Local Notation stack := (stack_sequence p).
  Local Notation start a := (Dispatching (path_function (path a)) (path_values (path a)) []).
  Local Notation enter := (activation_binding path (stack_call p δ)).
  Local Notation setup := (extended_setup_spec engine path m shared hold lease storage input maximum).
  Local Notation dispatch := (activation_spec engine path m shared hold enter).
  Local Notation endcall := (finish_spec engine path shared hold lease).
  Local Notation endargs := (operand_release_spec engine shared storage).

  (* After successful preparation execute precisely the selected
     activation. Its caller reclaims the function and operand leases
     in turn on both kinds of exit. *)
  Theorem wp_extended load finish drop h env args w (ctx : extended_context A Id) :
    valid engine w env args ∧ safe_counts maximum args ->
    (∀ Φ, run load h Φ ==∗ Φ (Returned (Some ctx))) ->
    realizable finish -> realizable drop ->
    setup load -∗ dispatch -∗ endcall finish -∗ endargs drop -∗
    input h env args -∗ shared w None -∗
    stack_wp p δ (start ctx.2.2.2) (λ out, ∃ t,
      ⌜eval_extended engine env args w (frame_output out) t⌝ ∗
      (input h env args ∗ success_refs hold out) ∗ shared t (pending out))%I.
  Proof.
    iIntros (Hvalid Hload Hfinish Hdrop) "Hinit Henter Hfn Hargs Henv Hw".
    iPoseProof (run_extended engine path m shared hold lease storage input maximum
      load enter finish drop h env args w Hvalid with "Hinit Henter Hfn Hargs Henv Hw") as "H".
    iApply (sequential_update stack δ).
    iMod (Hload with "H") as "H". iModIntro.
    iApply ("H" $! []). iIntros (out) "Hr".
    iApply (sequential_update stack δ).
    iMod (Hfinish with "Hr") as (_) "Hr".
    destruct out as [x|e]; iMod (Hdrop with "Hr") as (_) "Hr";
      iDestruct "Hr" as (t Heval) "[Hrefs [Ht Hw]]"; iModIntro;
      [iApply (wp_finish p δ t (Returned x) with "Ht")|iApply (wp_finish p δ t (Raised e) with "Ht")]; iIntros "Ht"; iExists t; by iFrame.
  Qed.

  (* The caller can also realize a failed reservation as a logical
     update alone, without entering any frame or acquiring a result. *)
  Theorem extended_unavailable load h env args w :
    valid engine w env args ∧ safe_counts maximum args ->
    (∀ Φ, run load h Φ ==∗ Φ (Returned None)) ->
    setup load -∗ input h env args -∗ shared w None ==∗
      ∃ t, ⌜eval_extended engine env args w (Returned None) t⌝ ∗
        input h env args ∗ shared t None.
  Proof.
    iIntros (Hvalid Hload) "#Hinit Henv Hw".
    iMod (Hload with "(Hinit [//] Henv Hw)") as (t Hprep) "[[Henv _] Hw]".
    iModIntro. iExists t. iFrame. iPureIntro. apply extended_setup.
    by exists (Returned None), t.
  Qed.
End Execution.
