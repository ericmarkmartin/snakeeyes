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
  NestedBinding.

Local Open Scope nat_scope.

Section Methods.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Hypothesis Hlink : counted_link ptr syms start n tail.
  Local Notation p := (nested_methods depth false ptr syms).
  Local Notation bodies := (nested_bodies depth false).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (methods ptr syms log_retain fallback).
  Local Notation code := (method_body syms Relay).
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
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=(unit*list nat)*state) (Id:=nat) δ).
  Local Notation reply slots :=
    (frame_reply δ (after_retain ptr γ graph roots outside 11 n w (unwinds slots result))).
  Hypothesis Hmatch : count_matches (external_count outside graph 11 + multiplicity 11 roots) n.

  Definition invokes f xs :=
    ∀ σ slots, suspended start σ slots ->
    token ((w,σ),None) -∗ object_store γ graph roots -∗ root γ 11 -∗
    run entry (f,xs) (reply slots).

  Lemma invoke_increment : invokes 15 [11].
  Proof.
    intros σ slots Hstack.
    exact (wp_closed_retain choose python ptr syms log_retain fallback δ γ graph roots
      outside 11 n 15 w σ _ slots tail eq_refl
      (inner_safe _ _ _ _ _ _ _ Hlink Hstack) (λ _ _ H, H) Hmatch).
  Qed.

  Lemma invoke_relay x : invokes x [] -> invokes 10 [x].
  Proof.
    intros Hinner σ slots [Htable Hstack].
    have Hfn : σ.(st_fntbl) !! relay_at syms = Some code.
    { rewrite Htable. exact (relay_code _ _ _ _ _ Hlink). }
    have Haddr : σ.(st_fntbl) !! invoke_at syms = None.
    { rewrite Htable. exact (invoke_import _ _ _ _ _ Hlink). }
    iIntros "Ht Hs Hx".
    iApply (wp_relay_call choose python ptr syms log_retain fallback δ 10 x w σ _
      eq_refl Hfn Haddr with "Ht").
    iIntros (a b hs Hpair) "Ht".
    pose proof (suspend_relay start σ slots syms _ _ _ _ (conj Htable Hstack) Hpair) as Hpush.
    iPoseProof (Hinner _ _ Hpush with "Ht Hs Hx") as "Hgo".
    iApply (run_wand with "Hgo"). iIntros (r) "H".
    iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as "((%Hr & %Hu & %Hpop & %Hcount) & Hs & Hx & Hnew)".
    destruct (unwind_frame _ _ _ _ _ Hpop) as (τ & Hfree & Hrest).
    iExists (u,mid). iFrame "Ht". iExists τ. iSplitR; first done.
    rewrite /after_retain. iFrame "Hs Hx Hnew". iPureIntro. by split_and!.
  Qed.

  (* At depth zero the Python code constants name Echo and its input.
     Every other thunk hands the next one to the generated C relay. *)
  Lemma invoke_thunk i : i ≤ depth -> invokes (thunk_id i) [].
  Proof.
    induction i as [|i IH]; intros Hle.
    - intros σ slots Hstack. iIntros "Ht Hs Hx".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id 0) 15 11 (Thunk 0)
        (thunk_code_id depth 0) (w,σ) _ (route_thunk depth 0 Hle) eq_refl with "Ht").
      iIntros "Ht". by iApply (invoke_increment _ _ Hstack with "Ht Hs Hx").
    - intros σ slots Hstack. iIntros "Ht Hs Hx".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id (S i)) 10 (thunk_id i)
        (Thunk (S i)) (thunk_code_id depth (S i)) (w,σ) _
        (route_thunk depth (S i) Hle) eq_refl with "Ht").
      iIntros "Ht".
      by iApply (invoke_relay _ (IH ltac:(lia)) _ _ Hstack with "Ht Hs Hx").
  Qed.

  Theorem invoke_chain : invokes 13 [10;thunk_id depth].
  Proof.
    intros σ slots Hstack. iIntros "Ht Hs Hx".
    iApply (wp_forward_caller choose api bodies native δ 13 10 (thunk_id depth) Outer 14
      (w,σ) _ eq_refl eq_refl with "Ht").
    iIntros "Ht".
    by iApply (invoke_relay _ (invoke_thunk _ (Nat.le_refl depth)) _ _ Hstack with "Ht Hs Hx").
  Qed.
End Methods.
