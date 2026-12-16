From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP CallerWP
  ExpressionProduct FrameControl StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeMissingWP NativeAdequacy
  NativeStackStorage NativeUnchanged.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NestedExecution RelayWP.
From SnakeEyes.CPython Require Import EchoAdequacy NestedBinding NestedRelay NoArgsSteps.

Local Open Scope nat_scope.

Section Error.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable site : option noargs_sites.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Hypothesis Hlink : counted_link_at site ptr syms start n tail.
  Local Notation bodies := (nested_bodies depth true).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation intact := (λ _ : val, bytes_at (address_of ptr 11) (ref_data n tail)).
  Context `{!invGS Σ, !objectsG Σ nat,
    !ghost_varG Σ (machine_state ((unit * list nat) * state) nat)}.
  Variable δ : gname.
  Variable γ : object_names.
  Variable graph : object_heap nat.
  Variable roots : gmultiset nat.
  Variable log : list nat.
  Local Notation w := (tt,log).

  (* The fallback starts with a reserved root for the exception.
     The outer owner of object 11 retains its only reference. *)
  Definition failure_resources := (object_store γ graph roots ∗ root γ 11 ∗ root γ 7)%I.

  Definition failed slots (r : api_result nat nat) (u : (unit * list nat) * state) :=
    (⌜r = Raised 7 ∧ u.1 = w ∧ unwinds slots intact (val_of_loc NULL_loc) u.2⌝ ∗
     failure_resources)%I.

  Local Notation follow := (forwards depth true ptr syms site start δ log failure_resources failed).

  Lemma forward_failure : follow 8 [].
  Proof.
    intros σ slots Hstack. iIntros "Ht Hready".
    have Hfallback : ∀ r u, fallback 8 [] w r u <-> r = Raised 7 ∧ u = w.
    { intros r [s xs]. change ((r = Raised 7 ∧ s = tt) ∧ xs = log <-> r = Raised 7 ∧ (s,xs) = w).
      by split; [intros [[-> ->] ->]|intros [-> [= -> ->]]]. }
    iApply (wp_missing_call choose python ptr (method_entry ptr syms) (chain_imports ptr syms site)
      fallback δ 8 [] w σ _ _ _ eq_refl Hfallback with "Ht").
    rewrite /failed. iFrame. iPureIntro. split; first done. split; first done.
    destruct Hlink as [_ _ _ (base & kind & Hbase & Ha) _ _ _].
    exact (release_unchanged _ _ _ _ _ _ _ _ Hbase Ha (proj2 Hstack)).
  Qed.

  Lemma error_frame rf slots r u :
    failed (rf_locs rf ++ slots) r u -∗ via_frame rf (failed slots) r u.
  Proof.
    iIntros "[(%Hr & %Hu & %Hpop) Hready]".
    destruct (unwind_frame _ _ _ _ _ Hpop) as (τ & Hfree & Hrest).
    iExists τ. iSplitR; first done. rewrite /failed. iFrame. by iPureIntro.
  Qed.

  Theorem error_chain : follow 13 [10;thunk_id depth].
  Proof.
    exact (forward_chain depth true ptr syms site start δ log failure_resources failed
      error_frame n tail Hlink
      (forward_relay depth true ptr syms site start δ log failure_resources failed
        error_frame n tail Hlink 8 forward_failure)).
  Qed.
End Error.
