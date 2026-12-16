From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects FrameScopes Evaluation
  CallStack CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP ExpressionTransition
  StackWP StackProgram StackRuns FrameTrace SavedGlobalModel SavedGlobalGraph
  SavedGlobalProgram SavedGlobalSupport NormalizeRuns GraphDispatch RelayBinding
  RelayTyping RelaySafety EvaluationEntry EvaluationFrame EvaluationVector EvaluationExtended
  EvaluationOperandWP ThunkEvaluation OuterEvaluation OuterEvaluationTrace OuterBindings.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation p := relay_lowered.
Local Notation start named := (Dispatching 10 (supplied_values named) []).
Local Notation loans named := (9 :: 11 :: operand_ids named).
Local Notation core γ := (graph_runtime binding_heap γ id (relay_extra γ)).

Theorem extended_frame_terminates named w r u :
  stack_terminates p (start named) (w,None) r u <->
    r = outer_result_id named w ∧ u = outer_result_world named w.
Proof.
  rewrite call_termination (normalized_calls binding_api relay_bodies relay_dispatch
    (callbacks (reject_call 7)) relay_analyzed). apply outer_call.
Qed.

(* Without a keyword the default goes straight to the current target.
   Passing the thunk can mutate the namespace before raising. Once the
   target is Echo the two possible inputs return distinct aliases. *)
Example extended_dispatch_cases :
  stack_terminates p (start true) (PickInstalled,None) (Returned 2) EchoInstalled ∧
  stack_terminates p (start true) (PickAndRaise,None) (Raised 7) EchoInstalled ∧
  stack_terminates p (start false) (PickAndRaise,None) (Raised 7) PickAndRaise ∧
  stack_terminates p (start true) (EchoInstalled,None) (Returned 3) EchoInstalled ∧
  stack_terminates p (start false) (EchoInstalled,None) (Returned 12) EchoInstalled.
Proof. by rewrite !extended_frame_terminates. Qed.

Section Evaluation.
  Variable sc : thunk_scopes.
  Hypothesis Hdrop : defers_outer sc.
  Variable space : bool.
  Local Notation engine := (outer_engine sc space).
  Local Notation env := extended_environment.
  Local Notation run_code named := (eval_extended engine env (extended_inputs named)).

  (* Setup may finish without running a single stack instruction.
     The caller keeps the keyword key, value and default as well as
     both namespace and code roots. *)
  Theorem unavailable_vector
      `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)} γ δ w :
    space = false ->
    extended_argument γ true env (extended_inputs true) -∗
    physical δ (core γ) w None ==∗
    ⌜run_code true w (Returned None) w⌝ ∗
    extended_argument γ true env (extended_inputs true) ∗ physical δ (core γ) w None.
  Proof.
    intros ->. iIntros "Harg Hw".
    iMod (extended_unavailable (outer_engine sc false) id relay_calls δ (core γ)
      (root γ) outer_lease (cached_storage γ) (extended_argument γ) 1
      (outer_load false) true env (extended_inputs true) w (outer_authorized sc false w true)
      with "[] Harg Hw") as (t Hrun) "[Harg Ht]".
    - by iIntros (Φ) "H".
    - by iApply outer_load_spec.
    - have [_ Heq] := proj1 (evaluated_outer sc false Hdrop true w _ _) Hrun.
      change (t = w) in Heq. subst t. iModIntro. by iFrame.
  Qed.

  Variable named : bool.
  Hypothesis Hspace : has_vector_space named space = true.

  Theorem actual_extended w r u :
    stack_terminates p (start named) (w,None) r u <->
      run_code named w (frame_output r) u.
  Proof.
    rewrite extended_frame_terminates (evaluated_outer sc space Hdrop named w).
    rewrite /extended_answer /extended_world Hspace.
    by destruct r, (outer_result_id named w); cbn; naive_solver.
  Qed.

  (* The external argument loans survive a nested dispatch that
     replaces the global and can raise before the outer frame returns. *)
  Theorem extended_safe w :
    adequate (Λ:=stack_language p) NotStuck (start named) (w,None)
      (λ r σ, r = outer_result_id named w ∧
        σ = (outer_result_world named w, pending r) ∧
        heap_closed (binding_heap σ.1) ∧
        Forall (live (binding_heap σ.1)) (exit_identity r :: loans named)).
  Proof.
    have Hroots : Forall (live (binding_heap w)) (relay_captures ++ loans named).
    { apply Forall_app. split; first apply relay_captures_live.
      constructor; [by exists (global_plain [16])|apply operands_live]. }
    pose action := (λ t r u, run_code named t (frame_output r) u).
    have Hwp : adequate (Λ:=stack_language p) NotStuck (start named) (w,None)
        (λ r σ, σ.2 = pending r ∧ dispatch_exit_facts action binding_heap
          9 (11 :: operand_ids named) w r σ.1).
    { apply (graph_dispatch_safe (stack_sequence p) _ _ _ _ _ _ resources relay_extra
        relay_captures (binding_closed w) Hroots).
      - by iIntros (γ) "H _ Hcap"; iFrame.
      - iIntros (Hinv γ δ) "H9 Hargs Hstate".
        iApply (sequential_wand (stack_sequence p) δ with "[-]").
        + iApply (wp_extended p engine id relay_calls δ (core γ) (root γ) outer_lease
            (cached_storage γ) (extended_argument γ) 1 (outer_load space) outer_stop
            outer_release named env (extended_inputs named) w (prepared_outer named)
            (outer_authorized sc space w named) with "[] [] [] [] [H9 Hargs] Hstate").
          * iIntros (Φ) "H". rewrite /outer_load /evaluation_update /= /loaded_context Hspace. done.
          * apply realize_evaluation_update.
          * apply realize_evaluation_update.
          * by iApply outer_load_spec.
          * by iApply enter_outer.
          * by iApply outer_stop_spec.
          * by iApply outer_release_spec.
          * rewrite /extended_argument list_roots_cons. by iFrame.
        + iIntros (r) "H". iDestruct "H" as (u Hrun) "[[[_ Hroots] Hr] Hu]".
          iEval (rewrite list_roots_cons) in "Hroots". iExists u. by iFrame. }
    destruct Hwp as [Hdone Hsteps]. constructor; last done.
    intros rest [u e] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (He & Hcode & Hheap & Hlive).
    apply (evaluated_outer sc space Hdrop named w) in Hcode as [Hr Hu].
    rewrite /extended_answer Hspace in Hr. rewrite /extended_world Hspace in Hu.
    cbn [fst snd] in Hu, He. subst e u. split; last done.
    by destruct r, (outer_result_id named w); inversion Hr.
  Qed.
End Evaluation.
