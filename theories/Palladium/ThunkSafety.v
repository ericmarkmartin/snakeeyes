From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects FrameScopes Evaluation CallStack
  CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Size Interop GraphHandles
  Realization.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP ExpressionTransition StackWP
  StackProgram StackRuns FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalProgram
  SavedGlobalSupport NormalizeRuns GraphDispatch RelayBinding RelayTyping EvaluationEntry
  EvaluationFrame EvaluationWP ThunkEvaluation ThunkBindings.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation p := relay_lowered.
Local Notation start := (Dispatching 3 [] []).
Local Notation changed := (binding_heap EchoInstalled).

Section Evaluation.
  Variable sc : thunk_scopes.
  Local Notation engine := (thunk_engine sc).
  Local Notation env := thunk_environment.
  Local Notation core γ := (graph_runtime binding_heap γ id (relay_extra γ)).

  Lemma actual_frame w r u :
    stack_terminates p start (w,None) r u <-> eval_frame engine thunk_site w r u.
  Proof.
    rewrite call_termination (normalized_calls binding_api relay_bodies relay_dispatch
      (callbacks (reject_call 7)) relay_analyzed).
    apply (relay_routes sc thunk_site w (selected_thunk w)).
  Qed.

  (* The entry permission is a property of the initial world. Once
     the thunk has changed the namespace, the same frame handle no
     longer licenses resuming that completed activation. *)
  Theorem exposed_thunk_safe w :
    w ≠ EchoInstalled ->
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ r σ, r = switch_answer w ∧ σ = (EchoInstalled,pending r) ∧
        ¬ may_enter engine σ.1 6 thunk_site 0 None ∧
        heap_closed changed ∧ Forall (live changed) [exit_identity r;6;3]).
  Proof.
    intros Hw.
    have Hentry : may_enter engine w 6 thunk_site 0 None by apply authorized_thunk.
    have Hroots : Forall (live (binding_heap w)) (relay_captures ++ [6;3]).
    { apply Forall_app. split; first apply relay_captures_live.
      constructor; first by exists (global_plain []).
      constructor; [by exists (global_plain [4;11])|done]. }
    have Hwp : adequate (Λ:=stack_language p) NotStuck start (w,None)
        (λ r σ, σ.2 = pending r ∧
          dispatch_exit_facts (eval_frame engine thunk_site) binding_heap 6 [3] w r σ.1).
    { apply (graph_dispatch_safe (stack_sequence p) _ _ _ _ _ _ resources relay_extra
        relay_captures (binding_closed w) Hroots).
      - by iIntros (γ) "H _ Hcap"; iFrame.
      - iIntros (Hinv γ δ) "H6 Hargs Hstate".
        iPoseProof (read_thunk sc γ δ) as "#Hread".
        iEval (rewrite /positional_refs big_sepL_singleton) in "Hargs".
        iPoseProof ("Hread" $! 6 6 thunk_site w with "[//] [H6 Hargs] Hstate") as "H".
        { by iFrame. }
        iDestruct "H" as "(%Hok & Hactive & Hclose & Hw)".
        iApply (sequential_wand (stack_sequence p) δ with "[-Hclose]").
        + iApply (wp_activation p engine id relay_calls δ (core γ) (root γ) thunk_site w
            (proj2 Hok) with "[] Hactive Hw"). by iApply enter_thunk.
        + iIntros (r) "H". iDestruct "H" as (u Hrun) "[[Ha Hr] Hu]".
          iDestruct ("Hclose" with "Ha") as "(_ & H6 & H3)".
          iExists u. rewrite /positional_refs big_sepL_singleton. by iFrame. }
    destruct Hwp as [Hdone Hsteps]. constructor; last done.
    intros rest [u e] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (He & Hframe & Hheap & Hlive).
    apply (thunk_dispatch sc w) in Hframe as [-> Hu].
    cbn [snd fst] in Hu, He. subst e u. split; first done. split; first done.
    split; last done. by rewrite authorized_thunk /=; naive_solver.
  Qed.

  Hypothesis Hrelease : ∀ w err u, FrameScopes.release sc 3 err w u <-> u = w.

  Theorem actual_code w r u :
    stack_terminates p start (w,None) r u <-> eval_code engine env w r u.
  Proof. by rewrite actual_frame (thunk_dispatch sc w) thunk_evaluation Hrelease. Qed.

  Theorem evaluated_thunk_safe w :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ r σ, r = switch_answer w ∧ σ = (EchoInstalled,pending r) ∧
        heap_closed changed ∧ Forall (live changed) [exit_identity r;4;11]).
  Proof.
    have Hroots : Forall (live (binding_heap w)) (relay_captures ++ [4;11]).
    { apply Forall_app. split; first apply relay_captures_live.
      constructor; first by exists (global_plain [15]).
      constructor; [by exists (global_namespace w)|done]. }
    have Hwp : adequate (Λ:=stack_language p) NotStuck start (w,None)
        (λ r σ, σ.2 = pending r ∧ dispatch_exit_facts (eval_code engine env) binding_heap
          4 [11] w r σ.1).
    { apply (graph_dispatch_safe (stack_sequence p) _ _ _ _ _ _ resources relay_extra
        relay_captures (binding_closed w) Hroots).
      - by iIntros (γ) "H _ Hcap"; iFrame.
      - iIntros (Hinv γ δ) "H4 Hargs Hstate".
        iEval (rewrite /positional_refs big_sepL_singleton) in "Hargs".
        iApply (sequential_wand (stack_sequence p) δ with "[-]").
        + iApply (wp_evaluation p engine id relay_calls δ (core γ) (root γ)
            thunk_lease (thunk_input γ) (load_thunk γ) (release_thunk γ) env env 3
            thunk_site w (thunk_environment_valid sc w) with "[] [] [] [H4 Hargs] Hstate").
          * iIntros (Φ) "H". iMod (realize_pin with "H") as (v) "$". done.
          * iIntros (x Φ) "H". by iApply realize_drop.
          * by iApply load_thunk_spec.
          * by iApply enter_thunk.
          * iApply release_thunk_spec. intros v err. by apply Hrelease.
          * by iFrame.
        + iIntros (r) "H". iDestruct "H" as (u Hrun) "[[(_ & H4 & H11) Hr] Hu]".
          iExists u. rewrite /positional_refs big_sepL_singleton. by iFrame. }
    destruct Hwp as [Hdone Hsteps]. constructor; last done.
    intros rest [u e] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (He & Hcode & Hheap & Hlive).
    apply (thunk_evaluation sc w) in Hcode as [-> Hdrop].
    apply Hrelease in Hdrop. cbn [snd fst] in Hdrop, He. by subst e u.
  Qed.
End Evaluation.
