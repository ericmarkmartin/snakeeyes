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
  ProbeExecution ProbeOwnership ProbeWP.

Local Open Scope nat_scope.

Section Agreement.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation p := (probe_program s model).
  Local Notation start := (probe_start s).
  Local Notation top := (Dispatching 13 [10;11] []).
  Local Notation initial := (((hook_start,log),start),None).
  Local Notation out := (name_exception (λ _ : unit,7) answer).

  Definition probe_observation (r : api_result nat nat)
      (u : machine_state (observed * state) nat) :=
    r = out ∧ u.2 = pending r ∧ u.1.1 = (final,log) ∧
    u.1.2.(st_fntbl) = start.(st_fntbl) ∧ extends_heap (probe_heap s) u.1.2.(st_heap) ∧
    vector_image u.1.2.(st_heap) probe_object (probe_target s) probe_class
      (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s) ∧
    heap_closed (field_heap final) ∧
    Forall (live (field_heap final)) (exit_identity r :: probe_pins).

  Theorem probe_safe :
    reader_update (Σ:=mixed_Σ) model answer final ->
    adequate (Λ:=stack_language p) NotStuck top initial probe_observation.
  Proof.
    intros Hreader. apply (token_adequacy (stack_language p) mixed_Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
    have Hp : rooted (field_heap hook_start) (list_to_set_disj probe_pins).
    { intros x Hx. apply elem_of_list_to_set_disj in Hx.
      exact (proj1 (Forall_forall _ _) pin_liveness x Hx). }
    iMod (bootstrap_graph _ _ (hook_closed _) Hp) as (γ) "(Hs & _ & Hr)".
    iEval (rewrite roots_from_multiset) in "Hr".
    iMod (lend_operands γ with "[$Hs $Hr]") as "Hledger".
    iPoseProof (wp_probe_call s model log answer final γ δ Hreader with "Ht Hledger") as "Hrun".
    iModIntro. iApply "Hrun". iIntros (r) "H".
    iDestruct "H" as (u) "(Ht & _ & %H & Hledger)".
    destruct H as (Hr & Hu & Htable & Hkeep).
    iDestruct (probe_live with "Hledger") as %Hlive.
    iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
    iExists (u,pending r). iFrame "Ht". iPureIntro.
    split; first done. split; first done. split; first done. split; first done.
    split; first done. split; last done.
    exact (vector_image_grows _ _ _ _ _ _ _ _ _ Hkeep (probe_image s)).
  Qed.

  (* Safety quantifies over every legal C allocation. A separate
     witness exercises a complete finite path through this table. *)
  Definition probe_verified :=
    adequate (Λ:=stack_language p) NotStuck top initial probe_observation ∧
    ∃ τ, stack_terminates p top initial out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ extends_heap (probe_heap s) τ.(st_heap).

  Theorem probe_agrees :
    reader_update (Σ:=mixed_Σ) model answer final -> probe_verified.
  Proof.
    intros H. split; first by apply probe_safe.
    exact (probe_completes s model log answer final (proj1 H)).
  Qed.
End Agreement.

Theorem probe_returns_name s log :
  probe_verified s (retained_lookup plain_hooks) log (Returned 6) retained_success.
Proof. apply probe_agrees, reader_success. Qed.

Theorem probe_propagates s log :
  probe_verified s (retained_lookup propagate_base) log (Raised tt) retained_error.
Proof. apply probe_agrees, reader_failure. Qed.
