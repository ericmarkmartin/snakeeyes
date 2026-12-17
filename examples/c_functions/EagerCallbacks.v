From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody FrameProducts StackWP StackGraph StackProgram ParticipantSum
  MemberRuns ProjectedMember ParticipantExtension TailService TailGraph TailExtension.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink.

From SnakeEyes.Palladium Require Import DescriptorGraph GetattrResume GetattrGraph RetryGraph
  SavedGlobalModel GetterHeap GetterModel GetterProgram GetterTyping EagerProgram EagerTyping.
From SnakeEyes.Examples.CFunctions Require Import GetterHistory EagerMethods.

Local Open Scope nat_scope.

Section Generated.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state EagerC.world nat)}.
  Variable kind : Eager.failure.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation host := (EagerC.host kind).
  Local Notation p := (EagerC.stack kind ptr syms).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Notation resources := (method_resources (Aux:=list nat) syms (access_extra γ)).
  Local Notation m := (EagerC.semantics kind ptr syms).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).

  (* The optional service keeps the caller's default while descriptor
     dispatch can run more Python frames and generated C entries. *)
  Theorem compiled_eager_link : ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    iApply (link_service_callbacks Eager.dispatch (Eager.host kind) host 7 ptr syms
      log_hold Eager.unary (λ _ _, eq_refl) (EagerC.layers kind) γ access_heap
      (access_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[[]|[]]]) "#Hcalls".
      + iApply (project_open_member erase (installed syms)
          (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2) (Eager.active kind) (EagerC.lifted kind)
          Eager.bodies (Eager.semantics kind) host (EagerC.frame_member kind)
          EagerC.choose (EagerC.native ptr syms) γ access_heap (access_extra γ)
          (λ v _, ⌜installed syms v⌝%I) δ key (inl key) with "Hcalls").
        * apply projection_double.
          -- by intros v t _ Hvt; rewrite /installed Hvt.
          -- exact (service_projection Eager.dispatch (Eager.host kind) host 7 ptr syms
               log_hold Eager.unary (λ _ _,eq_refl) (EagerC.layers kind)).
        * by iIntros (v) "$".
        * by intros v t e Hv Ht _; iIntros "_"; iModIntro.
        * intros f xs v Hsel _. by apply eager_ready.
      + have Hlive : tail_live graph EagerC.plan tt.
        { intros v. exact (descriptor_live access_model 7 15 access_getters
            ltac:(intros w; split; by exists (global_plain [])) (erase v)). }
        have Herror : ∀ v raw e, EagerC.plan v tt raw = AnswerNow (Raised e) ->
            resources v None ==∗ resources v (Some e) by iIntros (v raw e _) "$".
        iApply (graph_tail_body EagerC.plan tt γ graph resources Hlive Herror p
          (EagerC.pair_member kind ptr syms) δ with "Hcalls").
      + iApply (graph_getattr_body EagerC.reader EagerC.arity γ graph resources 7
          (λ raw v e t _, EagerC.arity_exact raw v e t)
          ltac:(intros v; by exists (global_plain [])) ltac:(by iIntros (v) "$")
          Eager.missing EagerC.clear p (EagerC.builtin_member kind ptr syms) δ
          with "[] Hcalls").
        * intros v. by exists (global_plain [7;15]).
        * iApply clear_matched_release. iApply release_pending.
          -- intros e v. exists v. by apply EagerC.clear_exact.
          -- intros e v t rs Hclear. apply EagerC.clear_exact in Hclear as ->.
             by iIntros "$ $".
  Qed.
End Generated.
