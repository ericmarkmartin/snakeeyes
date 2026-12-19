From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP CallerWP
  ExpressionProduct FrameControl StackProgram NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeCompletionWP NativeAdequacy
  NativeActivation NativeContinuation NativeStackStorage NativeUnchanged.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy CountedCall
  NestedRoots NestedCountSafety NestedErrorSafety ErrorNesting VectorServices
  DispatchBinding DispatchChain NestedStack.

Local Open Scope nat_scope.

Section Safety.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : vector_sites.
  Variable pick : slot_policy.
  Variable reject : chain_fallback.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable log : list nat.
  Hypothesis Hlink : dispatch_installation ptr syms c pick start n tail.
  Hypothesis Hn : count_matches 1 n.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation bodies f := (nested_bodies depth f).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python f := (frame_participant api (bodies f)).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).
  Local Notation graph := (nest_heap depth tt).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := ((w,start),None).

  Theorem dispatch_success_observed :
    adequate (Λ:=stack_language (dispatch_with depth false ptr syms c pick reject)) NotStuck
      top initial (λ r s, checked_exit ptr c start r s.1.2 ∧ nested_observation depth ptr n tail log r s).
  Proof.
    apply (counted_entry_observed imports reject). intros G O M δ γ.
    apply (passing_chain depth false ptr syms c pick reject start n tail Hlink).
    intros σ next Hsaved. iIntros "Ht [Hs Hx]".
    have Hsafe := dispatched_echo _ _ _ _ _ _ _ _ _ Hlink Hsaved.
    have Hmatch : count_matches (external_count (λ _ _, 0) graph 11 +
      multiplicity 11 (nested_pins depth)) n by rewrite initial_nested_count.
    iPoseProof (wp_counted_exit choose (python false) ptr syms imports reject δ γ graph
      (nested_pins depth) (λ _ _, 0) 11 n 15 w σ _ tail eq_refl Hsafe
      (λ _ τ H, ex_intro _ τ (proj1 (proj2 H))) Hmatch with "Ht Hs Hx") as "H".
    iApply (run_wand with "H").
    iIntros (r) "H". iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as "((%Hr & %Hu & %Hobs & %Hcount) & Hs & Hx & Hnew)".
    destruct Hobs as [Htable [_ [Hresume Htest]]].
    iExists (u,mid). iFrame "Ht". iSplitR; first by iPureIntro; subst r.
    iExists (counted_result object n tail),(val_of_loc object).
    iSplitR.
    { iPureIntro. split; last done. exact (eq_trans Htable (proj1 Hsaved)). }
    iIntros (τ _ Hword). rewrite /after_retain. iFrame "Hs Hx Hnew".
    iPureIntro. split; first done. split; first done. split; last done.
    by apply unwinds_nil.
  Qed.

  (* The missing-call branch reaches one more vector dispatcher.
     Every direct frame checks the same pending exception. None of
     the three functions changes the original object's header. *)
  Theorem dispatch_error_observed :
    rejection_rule ptr c start n tail reject ->
    adequate (Λ:=stack_language (dispatch_with depth true ptr syms c pick reject)) NotStuck
      top initial (λ r s, checked_exit ptr c start r s.1.2 ∧ error_observation depth ptr n tail log r s).
  Proof.
    intros Hreject. apply (error_entry_observed imports reject); first done. intros G O M δ γ.
    apply (passing_chain depth true ptr syms c pick reject start n tail Hlink).
    apply (passing_relay depth true ptr syms c pick reject start n tail Hlink δ log _ _ 8).
    intros σ next Hsaved. iIntros "Ht Hready".
    destruct (Hreject σ next log Hsaved) as (code & ρ & Hfallback & Hsafe).
    iApply (wp_resolved_call choose (python true) ptr (method_entry ptr syms) imports
      reject δ 8 [] w σ (Raised 7) w ρ code _ _ eq_refl Hfallback Hsafe with "Ht").
    iIntros (mid (Hft & Htest & Hreturn)).
    iSplitR; first done.
    iExists (λ _, bytes_at object (ref_data n tail)),(val_of_loc NULL_loc).
    iSplitR.
    { iPureIntro. split; last done. by rewrite Hft (proj1 Hsaved). }
    iIntros (τ _ Hbytes). rewrite /failed. iFrame. iPureIntro.
    split; first done. split; first done. by apply unwinds_nil.
  Qed.

  Theorem dispatch_success_with :
    adequate (Λ:=stack_language (dispatch_with depth false ptr syms c pick reject)) NotStuck
      top initial (nested_observation depth ptr n tail log).
  Proof.
    eapply adequate_project. apply dispatch_success_observed.
  Qed.

  Theorem dispatch_error_with :
    rejection_rule ptr c start n tail reject ->
    adequate (Λ:=stack_language (dispatch_with depth true ptr syms c pick reject)) NotStuck
      top initial (error_observation depth ptr n tail log).
  Proof.
    intros Hreject. eapply adequate_project. by apply dispatch_error_observed.
  Qed.
End Safety.

Theorem dispatch_success depth ptr syms c pick start n tail log :
  dispatch_installation ptr syms c pick start n tail -> count_matches 1 n ->
  adequate (Λ:=stack_language (dispatched_program depth false ptr syms c pick)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (nested_observation depth ptr n tail log).
Proof. apply dispatch_success_with. Qed.

Theorem dispatch_error depth ptr syms c pick start n tail log :
  dispatch_installation ptr syms c pick start n tail -> count_matches 1 n ->
  start.(st_fntbl) !! occurred_at c = None ->
  adequate (Λ:=stack_language (dispatched_program depth true ptr syms c pick)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (error_observation depth ptr n tail log).
Proof.
  intros Hlink Hn Habsent. apply dispatch_error_with; [done|done|].
  exact (default_rejection _ _ _ _ _ _ _ Hlink Habsent).
Qed.
