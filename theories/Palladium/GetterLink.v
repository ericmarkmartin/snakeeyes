From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop ItemCalls Attributes.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantSum MemberRuns
  FlowBody FlowProgram DescriptorGraph DescriptorContract SavedGlobalModel
  GetterHeap GetterModel GetterProgram GetterOutcome GetterTyping.

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime access_heap γ id (access_extra γ))).
  Local Notation hold := (root γ).
  Local Notation entry := (stack_call access_stack δ).
  Local Notation read := (nested_member (right_member access_python access_service)
    (python_member access_dispatch access_host access_native)).

  Theorem linked_access : ⊢ call_spec access_semantics runtime hold entry.
  Proof.
    iApply (link_graph_host access_dispatch access_host 7 γ access_heap (access_extra γ) δ
      access_unary).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[]]) "#Hcalls".
      + iApply (flow_open access_api no_bits access_bodies access_host
          (left_member access_python access_service) access_dispatch access_native key γ
          access_heap (access_extra γ) δ with "Hcalls").
        intros. by eapply access_ready.
      + have Herr : ∀ w, live (access_heap w) 7 ∧ live (access_heap w) 15
          by intros w; split; exists (global_plain []).
        iApply (descriptor_body access_model 7 15 access_getters Herr
          access_stack read γ (access_extra γ) δ with "Hcalls").
        by iIntros (w e _) "$".
  Qed.

  (* The dispatch service and the dynamic Python wrapper offer the
     very same read relation and return one separately owned result. *)
  Definition read_operation fn :=
    item_call_spec (registered_state runtime hold fn) hold hold hold access_op
      (registered_pair fn entry).

  Theorem service_contract : ⊢ read_operation 3.
  Proof.
    iApply (descriptor_read access_model 7 15 access_stack read runtime hold 3 entry
      with "[]"); first done. iApply linked_access.
  Qed.

  Theorem dynamic_contract : ⊢ read_operation 22.
  Proof.
    iApply (pair_service access_semantics runtime hold 22 entry access_op with "[]").
    - intros x n w r t. apply dynamic_reads.
    - iApply linked_access.
  Qed.

  Corollary dynamic_observation :
    ⊢ read_spec (access_attrs access_calls) (registered_state runtime hold 22)
      (identity_receiver hold) (registered_pair 22 entry).
  Proof.
    iApply (read_view _ _ _ _ with "[]"). iApply dynamic_contract.
  Qed.
End Link.
