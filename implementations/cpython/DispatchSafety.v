From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP CallerWP
  ExpressionProduct FrameControl StackProgram NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeMissingWP NativeAdequacy
  NativeActivation NativeContinuation NativeStackStorage NativeUnchanged.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy CountedCall
  NestedRoots NestedCountSafety NestedErrorSafety ErrorNesting VectorServices
  DispatchBinding DispatchChain.

Local Open Scope nat_scope.

Section Safety.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : vector_sites.
  Variable pick : slot_policy.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable log : list nat.
  Hypothesis Hlink : dispatch_installation ptr syms c pick start n tail.
  Hypothesis Hn : count_matches 1 n.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation bodies f := (nested_bodies depth f).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python f := (frame_participant api (bodies f)).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).
  Local Notation graph := (nest_heap depth tt).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := ((w,start),None).

  Theorem dispatch_success :
    adequate (Λ:=stack_language (dispatched_program depth false ptr syms c pick)) NotStuck
      top initial (nested_observation depth ptr n tail log).
  Proof.
    apply (counted_entry_safe imports). intros G O M δ γ.
    apply (passing_chain depth false ptr syms c pick start n tail Hlink).
    intros σ next Hsaved. iIntros "Ht [Hs Hx]".
    have Hsafe := dispatched_echo _ _ _ _ _ _ _ _ _ Hlink Hsaved.
    have Hmatch : count_matches (external_count (λ _ _, 0) graph 11 +
      multiplicity 11 (nested_pins depth)) n by rewrite initial_nested_count.
    iPoseProof (wp_counted_exit choose (python false) ptr syms imports fallback δ γ graph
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
  Theorem dispatch_error :
    adequate (Λ:=stack_language (dispatched_program depth true ptr syms c pick)) NotStuck
      top initial (error_observation depth ptr n tail log).
  Proof.
    apply (error_entry_safe imports); first done. intros G O M δ γ.
    apply (passing_chain depth true ptr syms c pick start n tail Hlink).
    apply (passing_relay depth true ptr syms c pick start n tail Hlink δ log _ _ 8).
    intros σ next Hsaved. iIntros "Ht Hready".
    have Hfallback : ∀ r u, fallback 8 [] w r u <-> r = Raised 7 ∧ u = w.
    { intros r [s xs]. change ((r = Raised 7 ∧ s = tt) ∧ xs = log <-> r = Raised 7 ∧ (s,xs) = w).
      by split; [intros [[-> ->] ->]|intros [-> [= -> ->]]]. }
    iApply (wp_missing_call choose (python true) ptr (method_entry ptr syms) imports
      fallback δ 8 [] w σ _ _ _ eq_refl Hfallback with "Ht").
    iSplitR; first (iPureIntro; exact (missing_ready _ _ _ _ _ _ _ _ _ Hlink Hsaved)).
    destruct Hlink as [_ _ (base & kind & Hbase & Ha) _ _ _ _].
    iExists (λ _, bytes_at object (ref_data n tail)),(val_of_loc NULL_loc).
    iSplitR.
    { iPureIntro. split; first exact (proj1 Hsaved).
      exact (activation_unchanged _ _ _ _ _ _ _ _ Hbase Ha (proj2 Hsaved)). }
    iIntros (τ _ Hbytes). rewrite /failed. iFrame. iPureIntro.
    split; first done. split; first done. by apply unwinds_nil.
  Qed.
End Safety.
