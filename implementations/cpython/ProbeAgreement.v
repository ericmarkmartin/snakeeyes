From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride RetainedHook
  CallStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphBootstrap HookOverride.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP TokenAdequacy
  ExpressionEffects ExpressionTransition ExpressionGraph ExpressionHook ExpressionHookOwnership
  StackWP StackRuns StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeFraming NativeUnchanged.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedSafety.
From SnakeEyes.CPython Require Import VectorImage VectorProbeInstance ProbeRelay ProbeProgram
  ProbeExecution ProbeOwnership ProbeInstallation ProbeWP.

Local Open Scope nat_scope.

Section Agreement.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation p := (probe_program s model).
  Variable start : state.
  Local Notation top := (Dispatching 13 [10;11] []).
  Local Notation initial := (((hook_start,log),start),None).
  Local Notation out := (name_exception (λ _ : unit,7) answer).

  Definition installed_observation (r : api_result nat nat)
      (u : machine_state (observed * state) nat) :=
    r = out ∧ u.2 = pending r ∧ u.1.1 = (final,log) ∧
    u.1.2.(st_fntbl) = start.(st_fntbl) ∧ extends_heap start.(st_heap) u.1.2.(st_heap) ∧
    vector_image u.1.2.(st_heap) probe_object (probe_target s) probe_class
      (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s) ∧
    heap_closed (field_heap final) ∧
    Forall (live (field_heap final)) (exit_identity r :: probe_pins).

  Hypothesis Hinstall : reader_installation s out start.

  Theorem installed_probe_safe :
    reader_update (Σ:=mixed_Σ) model answer final ->
    adequate (Λ:=stack_language p) NotStuck top initial installed_observation.
  Proof.
    intros Hreader. apply (token_adequacy (stack_language p) mixed_Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
    have Hp : rooted (field_heap hook_start) (list_to_set_disj probe_pins).
    { intros x Hx. apply elem_of_list_to_set_disj in Hx.
      exact (proj1 (Forall_forall _ _) pin_liveness x Hx). }
    iMod (bootstrap_graph _ _ (hook_closed _) Hp) as (γ) "(Hs & _ & Hr)".
    iEval (rewrite roots_from_multiset) in "Hr".
    iMod (lend_operands γ with "[$Hs $Hr]") as "Hledger".
    iPoseProof (wp_probe_call s model log answer final start Hinstall γ δ Hreader with "Ht Hledger") as "Hrun".
    iModIntro. iApply "Hrun". iIntros (r) "H".
    iDestruct "H" as (u) "(Ht & _ & %H & Hledger)".
    destruct H as (Hr & Hu & Htable & Hkeep).
    iDestruct (probe_live with "Hledger") as %Hlive.
    iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
    iExists (u,pending r). iFrame "Ht". iPureIntro.
    split; first done. split; first done. split; first done. split; first done.
    split; first done. split; last done.
    exact (vector_image_grows _ _ _ _ _ _ _ _ _ Hkeep
      (vector_image_grows _ _ _ _ _ _ _ _ _ (reader_image _ _ _ Hinstall) (probe_image s))).
  Qed.

  (* Safety quantifies over every legal C allocation. A separate
     witness exercises a complete finite path through this table. *)
  Definition installed_verified :=
    adequate (Λ:=stack_language p) NotStuck top initial installed_observation ∧
    ∃ τ, stack_terminates p top initial out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ extends_heap start.(st_heap) τ.(st_heap).

  Theorem installed_probe_agrees :
    reader_space s start -> reader_update (Σ:=mixed_Σ) model answer final -> installed_verified.
  Proof.
    intros Hspace H. split; first by apply installed_probe_safe.
    exact (installed_probe_completes s model log answer final start Hinstall Hspace (proj1 H)).
  Qed.
End Agreement.

(* The original table imports both the thread and result services. *)
Definition probe_observation s log answer final :=
  installed_observation s log answer final (probe_start s).
Definition probe_verified s model log answer final :=
  installed_verified s model log answer final (probe_start s).

Theorem probe_safe s model log answer final :
  reader_update (Σ:=mixed_Σ) model answer final ->
  adequate (Λ:=stack_language (probe_program s model)) NotStuck (Dispatching 13 [10;11] [])
    (((hook_start,log),probe_start s),None) (probe_observation s log answer final).
Proof. exact (installed_probe_safe s model log answer final _ (probe_installation s _)). Qed.

Theorem probe_agrees s model log answer final :
  reader_update (Σ:=mixed_Σ) model answer final -> probe_verified s model log answer final.
Proof.
  exact (installed_probe_agrees s model log answer final _ (probe_installation s _)
    (probe_available s)).
Qed.

Theorem probe_returns_name s log :
  probe_verified s (retained_lookup plain_hooks) log (Returned 6) retained_success.
Proof. apply probe_agrees, reader_success. Qed.

Theorem probe_propagates s log :
  probe_verified s (retained_lookup propagate_base) log (Raised tt) retained_error.
Proof. apply probe_agrees, reader_failure. Qed.
