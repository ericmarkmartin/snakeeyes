From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Lookup BuiltinGetattr
  Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop ItemCalls Contract.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantSum
  FlowProgram FrameMemberWP DescriptorGraph DescriptorContract RegisteredArgs
  GetattrResume GetattrGraph RetryGraph SavedGlobalModel GetterHeap GetterModel
  GetterProgram GetterTyping EagerProgram EagerPaths EagerTyping EagerDispatch.

Import Eager.
Definition default_args (x : nat) (p : nat * nat) := [x;p.1;p.2].
Definition outer_args (read : nat) (p : nat * nat * nat) := [read;p.1.1;p.1.2;p.2].

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state access_state nat)}.
  Variable kind : failure.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime access_heap γ id (access_extra γ))).
  Local Notation hold := (root γ).
  Local Notation entry := (stack_call (stack kind) δ).
  Local Notation m := (semantics kind).

  Theorem eager_linked : ⊢ call_spec m runtime hold entry.
  Proof.
    iApply (link_graph_host dispatch (host kind) 7 γ access_heap (access_extra γ) δ unary).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[[]|[]]]) "#Hcalls".
      + iApply (member_frame_open (api kind) bodies (host kind)
          (left_member (frames kind) services) access_native m γ
          access_heap (access_extra γ) key δ with "Hcalls").
        intros. by apply eager_ready.
      + have Herr : ∀ w, live (access_heap w) 7 ∧ live (access_heap w) 15
          by intros w; split; exists (global_plain []).
        iApply (descriptor_body access_model 7 15 access_getters Herr
          (stack kind) (eager_pair_member kind) γ (access_extra γ) δ with "Hcalls").
        by iIntros (w e _) "$".
      + iApply (graph_getattr_body reader arity γ access_heap (access_extra γ)
          7 ltac:(by intros) ltac:(intros w; by exists (global_plain []))
          ltac:(by iIntros (w) "$") missing Eager.clear (stack kind) (eager_builtin_member kind) δ
          with "[] Hcalls").
        * intros w. by exists (global_plain [7;15]).
        * iApply clear_matched_release. iApply discard_pending. by iIntros (w e) "$".
  Qed.

  (* Both arities use the same registered identity and the same
     implementation. The default remains a separate argument loan. *)
  Theorem eager_pair_service :
    ⊢ item_call_spec (registered_state runtime hold 10) hold hold hold
      (get (lookup kind) Attribute) (registered_pair 10 entry).
  Proof.
    iApply (pair_service m runtime hold 10 entry _ with "[]").
    - intros x n w r t Hrun. exact (proj1 (eager_getattr kind [x;n] w r t) Hrun).
    - iApply eager_linked.
  Qed.

  Theorem eager_default_service :
    ⊢ item_call_spec (registered_state runtime hold 10) hold
      (λ p, hold p.1 ∗ hold p.2)%I hold
      (λ x p, with_default (lookup kind) x p.1 p.2)
      (registered_args 10 entry default_args).
  Proof.
    iApply (args_service m runtime hold 10 entry default_args _ _ _ with "[]").
    - intros x [n d]. by rewrite /positional_refs /default_args !big_sepL_cons
        big_sepL_nil bi.sep_emp.
    - intros x [n d] w r t Hrun. exact (proj1 (eager_getattr kind [x;n;d] w r t) Hrun).
    - iApply eager_linked.
  Qed.

  Theorem eager_outer_service :
    ⊢ item_call_spec (registered_state runtime hold 24) hold
      (λ p, hold p.1.1 ∗ hold p.1.2 ∗ hold p.2)%I hold
      (λ read p, eager_action (calls kind) read p.1.1 p.1.2 p.2)
      (registered_args 24 entry outer_args).
  Proof.
    iApply (args_service m runtime hold 24 entry outer_args _ _ _ with "[]").
    - intros read [[x n] make]. by rewrite /positional_refs /outer_args !big_sepL_cons
        big_sepL_nil bi.sep_emp.
    - intros read [[x n] make] w r t Hrun. by apply eager_summary.
    - iApply eager_linked.
  Qed.
End Link.
