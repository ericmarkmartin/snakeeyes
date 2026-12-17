From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  CallerWP ExpressionProduct FrameControl FrameThunk StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NestedExecution RelayWP.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy CountedCall
  NestedBinding NestedRelay NoArgsSteps.

Local Open Scope nat_scope.

Section Methods.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable site : option noargs_sites.
  Hypothesis Hlink : counted_link_at site ptr syms start n tail.
  Local Notation p := (chain_program depth false ptr syms site).
  Local Notation bodies := (nested_bodies depth false).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation object := (address_of ptr 11).
  Local Notation result := (counted_result object n tail).
  Context `{!invGS Σ, !objectsG Σ nat,
    !ghost_varG Σ (machine_state ((unit * list nat) * state) nat)}.
  Variable δ : gname.
  Variable γ : object_names.
  Variable graph : object_heap nat.
  Variable roots : gmultiset nat.
  Variable outside : object_heap nat -> nat -> nat.
  Variable log : list nat.
  Local Notation w := (tt,log).
  Local Notation inputs := (object_store γ graph roots ∗ root γ 11)%I.
  Local Notation reply slots :=
    (after_retain ptr γ graph roots outside 11 n w (unwinds slots result)).
  Local Notation follow := (forwards depth false ptr syms site start δ log inputs
    (λ slots, reply slots)).
  Hypothesis Hmatch : count_matches (external_count outside graph 11 + multiplicity 11 roots) n.

  Lemma invoke_increment : follow 15 [11].
  Proof.
    intros σ slots Hstack. iIntros "Ht [Hs Hx]".
    by iApply (wp_closed_retain choose python ptr syms (chain_imports ptr syms site)
      (keep_c fallback) δ γ graph roots outside 11 n 15 w σ _ slots tail eq_refl
      (inner_safe _ _ _ _ _ _ _ Hlink Hstack) (λ _ _ H, H) Hmatch with "Ht Hs Hx").
  Qed.

  Lemma after_frame rf slots r u :
    reply (rf_locs rf ++ slots) r u -∗ via_frame rf (reply slots) r u.
  Proof.
    iIntros "((%Hr & %Hu & %Hpop & %Hcount) & Hs & Hx & Hnew)".
    destruct (unwind_frame _ _ _ _ _ Hpop) as (τ & Hfree & Hrest).
    iExists τ. iSplitR; first done. rewrite /after_retain.
    iFrame "Hs Hx Hnew". iPureIntro. by split_and!.
  Qed.

  Theorem invoke_chain : follow 13 [10;thunk_id depth].
  Proof.
    exact (forward_chain depth false ptr syms site start δ log inputs
      (λ slots, reply slots) after_frame n tail Hlink invoke_increment).
  Qed.
End Methods.
