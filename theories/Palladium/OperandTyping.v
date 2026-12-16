From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack CallExecution Participants CheckGraph.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionMachine
  ExpressionBoundary StackWP ParticipantSum MemberRuns Flow FlowTyping FlowOperands
  SortServices SortOperations FlowBody FlowProgram DescriptorGraph SavedGlobalModel
  GetterHeap GetterModel GetterProgram GetterTyping OperandProgram OperandOutcome.

Section Link.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Lemma operand_services key inputs w :
    route_services operand_effective no_bits (Flow.table (operand_bodies key)) γ
      access_heap (private_roots (access_extra γ)) SharedCalls (operand_code key) inputs w.
  Proof.
    destruct key; try by apply call_only_services; repeat split.
    cbn [operand_code access_code route_services].
    eapply services_name with (x:=12); first done.
    split; [intros _; apply access_target_support|intros; by apply no_services].
  Qed.

  Theorem operand_ready key f xs w :
    operand_dispatch f xs w = PythonFrame (inl key) ->
    flow_ready (Σ:=Σ) access_api no_bits operand_bodies operand_host
      operand_dispatch access_native key γ access_heap (access_extra γ) xs w.
  Proof.
    intros H%operand_dispatch_arity. exists (operand_code key). split.
    - rewrite H. apply operand_checked.
    - split; last apply operand_services. apply check_roots_exact. by destruct key as [|[]|].
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime access_heap γ id (access_extra γ))).
  Local Notation hold := (root γ).
  Local Notation entry := (stack_call operand_stack δ).
  Local Notation read := (nested_member (right_member operand_python access_service)
    (python_member operand_dispatch operand_host access_native)).

  (* The descriptor service and the Python frames share one stack.
     The two-argument Python entry is selected on dispatch, after the
     argument expressions have run, even if pick was loaded earlier. *)
  Theorem linked_operands : ⊢ call_spec operand_semantics runtime hold entry.
  Proof.
    iApply (link_graph_host operand_dispatch operand_host 7 γ access_heap (access_extra γ) δ
      operand_unary).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[]]) "#Hcalls".
      + iApply (flow_open access_api no_bits operand_bodies operand_host
          (left_member operand_python access_service) operand_dispatch access_native key γ
          access_heap (access_extra γ) δ with "Hcalls").
        intros. by eapply operand_ready.
      + have Herr : ∀ w, live (access_heap w) 7 ∧ live (access_heap w) 15
          by intros w; split; exists (global_plain []).
        iApply (descriptor_body access_model 7 15 access_getters Herr
          operand_stack read γ (access_extra γ) δ with "Hcalls").
        by iIntros (w e _) "$".
  Qed.
End Link.
