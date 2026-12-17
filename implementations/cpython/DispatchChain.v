From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP CallerWP
  ExpressionProduct FrameControl StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeActivation NativeContinuation.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import VectorServices DispatchLink DispatchWP DispatchRelayWP
  NestedStack DispatchBinding MaskService ReplyService.

Local Open Scope nat_scope.

Section Calls.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : vector_sites.
  Variable pick : slot_policy.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Hypothesis Hlink : dispatch_installation ptr syms c pick start n tail.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation p := (dispatched_program depth fails ptr syms c pick).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state ((unit * list nat) * state) nat)}.
  Variable δ : gname.
  Variable log : list nat.
  Local Notation w := (tt,log).
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=(unit*list nat)*state) (Id:=nat) δ).
  Variable ready : iProp Σ.
  Variable post : api_result nat nat -> (unit * list nat) * state -> iProp Σ.

  Definition dispatch_passes := passes depth fails ptr syms imports δ log
    (awaiting start) ready (λ next, with_test ptr c (via_activation start next post)).

  Lemma passing_relay x : dispatch_passes x [] -> dispatch_passes 10 [x].
  Proof.
    intros Hinner σ outer Hsaved. iIntros "Ht Hr".
    have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ Hlink Hsaved.
    have Hcode : full_link syms c pick σ.
    { unfold full_link, dispatch_link, mask_link, reply_link. rewrite (proj1 Hsaved).
      exact (relay_installation _ _ _ _ _ _ _ Hlink). }
    iApply (wp_dispatched_relay choose python ptr syms c pick fallback δ 10 x w σ _
      eq_refl Hcode Hvalid with "Ht").
    iIntros (h inner Hnew) "Ht".
    have Hfull : awaiting start (entry_state σ h) (λ φ, inner (outer φ)).
    { split; first exact (proj1 Hsaved). exact (compose_activation _ _ _ _ _ (proj2 Hsaved) Hnew). }
    iPoseProof (Hinner _ _ Hfull with "Ht Hr") as "H".
    iApply (run_wand with "H"). iIntros (r) "H". iDestruct "H" as (u) "[Ht Hu]".
    iDestruct "Hu" as "[Htest Hu]". iExists u. iFrame "Ht". iSplitL "Htest"; first done.
    by iApply (activation_split _ _ _ _ _ _ _ (proj1 Hsaved) with "Hu").
  Qed.

  (* The same Python proof is used for either kind of leaf. The C
     route can be selected separately for every callable. *)
  Theorem passing_chain :
    dispatch_passes (next_method fails 0).1 [(next_method fails 0).2] ->
    token ((w,start),None) -∗ ready -∗
    run entry (13,[10;thunk_id depth]) (frame_reply δ post).
  Proof.
    intros Hleaf.
    have Hchain := through_chain depth fails ptr syms imports δ log
      (awaiting start) ready (λ next, with_test ptr c (via_activation start next post)) passing_relay Hleaf.
    iIntros "Ht Hr".
    iPoseProof (Hchain _ _ (awaiting_empty start) with "Ht Hr") as "H".
    iApply (run_wand with "H"). iIntros (r) "H". iDestruct "H" as (u) "[Ht Hu]".
    iDestruct "Hu" as "[_ Hu]". iExists u. iFrame. by iApply (activation_done with "Hu").
  Qed.
End Calls.
