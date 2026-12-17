From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop ItemCalls Attributes
  Contract Effects Argument Methods.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantSum MemberRuns
  FlowProgram FrameMemberWP DescriptorPlan DescriptorGraph DescriptorContract SavedGlobalModel
  GetterHeap GetterModel GetterProgram GetterTyping DoubleRead DoubleReadReady DoubleReadRuns.

Import Reads.

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable first : bool.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime access_heap γ id (access_extra γ))).
  Local Notation hold := (root γ).
  Local Notation entry := (stack_call (stack first) δ).

  (* All the frames, the descriptor service and native Echo use
     the same physical machine token and graph. *)
  Theorem double_read_linked : ⊢ call_spec (semantics first) runtime hold entry.
  Proof.
    iApply (link_graph_host dispatch (host first) 7 γ access_heap (access_extra γ) δ unary).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[]]) "#Hcalls".
      + iApply (member_frame_open access_api (bodies first) (host first)
          (left_member (python first) access_service) access_native (semantics first) γ
          access_heap (access_extra γ) key δ with "Hcalls").
        intros. by apply read_stack_ready.
      + have Herr : ∀ w, live (access_heap w) 7 ∧ live (access_heap w) 15
          by intros w; split; exists (global_plain []).
        iApply (descriptor_body access_model 7 15 access_getters Herr
          (stack first) (nested_member (right_member (python first) access_service)
            (python_member dispatch (host first) access_native)) γ (access_extra γ) δ
          with "Hcalls").
        by iIntros (w e _) "$".
  Qed.

  (* Re-export the same entry as an ordinary owned attribute lookup.
     The registration retains its own reference to the callable. *)
  Theorem double_read_owned :
    ⊢ item_call_spec (registered_state runtime hold 3) hold hold hold
      (fields first) (registered_pair 3 entry).
  Proof.
    iApply (pair_service (semantics first) runtime hold 3 entry (fields first) with "[]").
    - intros x n w r t. apply read_service.
    - iApply double_read_linked.
  Qed.

  Corollary double_read_observation :
    ⊢ read_spec (access_attrs (calls first)) (registered_state runtime hold 3)
        (identity_receiver hold) (registered_pair 3 entry).
  Proof. iApply (read_view _ _ _ _ with "[]"). iApply double_read_owned. Qed.
  Definition pair_entry :=
    reindex_binding entry (λ args : nat * (nat * nat), (24,[args.1;args.2.1;args.2.2])).

  (* This client contract is relational. Even the read and picker
     functions are borrowed inputs, so callers can supply the same
     identity for both without surrendering either occurrence. *)
  Theorem double_read_contract :
    ⊢ item_call_spec (registered_state runtime hold 24) hold
      (λ p, hold p.1 ∗ hold p.2)%I hold
      (λ pick p, read_pair first pick p.1 p.2) pair_entry.
  Proof.
    iIntros "!>" (pick [read x] w) "Hp [Hr Hx] [Hf Hw]".
    iPoseProof double_read_linked as "#Hlinked".
    iPoseProof ("Hlinked" $! 24 ([pick;read;x]) w with "Hf [Hp Hr Hx] Hw") as "Hcall".
    { rewrite /Interop.positional_refs !big_sepL_cons. by iFrame. }
    iApply (run_wand entry with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "((Hf & Hargs & Hresult) & Hw)".
    iEval (rewrite /Interop.positional_refs !big_sepL_cons) in "Hargs".
    iDestruct "Hargs" as "(Hp & Hr & Hx & _)". iExists after.
    iSplit; first by iPureIntro; apply two_requests. by iFrame.
  Qed.
End Link.
