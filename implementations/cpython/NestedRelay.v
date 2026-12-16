From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  CallerWP ExpressionProduct FrameControl FrameThunk StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeStackStorage NativeInitialize.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NestedExecution RelayWP.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy CountedCall
  NestedBinding NoArgsSteps NoArgsRelay NoArgsRelayWP.

Local Open Scope nat_scope.

Section Relay.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable site : option noargs_sites.
  Variable start : state.
  Local Notation p := (chain_program depth fails ptr syms site).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (chain_native ptr syms site).
  Local Notation code := (method_body syms Relay).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state ((unit * list nat) * state) nat)}.
  Variable δ : gname.
  Variable log : list nat.
  Local Notation w := (tt,log).
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=(unit*list nat)*state) (Id:=nat) δ).
  Variable ready : iProp Σ.
  Variable post : list (loc * layout) -> api_result nat nat -> (unit * list nat) * state -> iProp Σ.

  (* The body at the bottom of the chain may return a new reference
     or propagate an exception. Every active frame must be releasable. *)
  Definition forwards f xs :=
    ∀ σ slots, suspended start σ slots ->
    token ((w,σ),None) -∗ ready -∗
    run entry (f,xs) (frame_reply δ (post slots)).

  Hypothesis pop : ∀ rf slots r u, post (rf_locs rf ++ slots) r u -∗ via_frame rf (post slots) r u.
  Variable n : Z.
  Variable tail : val.
  Hypothesis Hlink : counted_link_at site ptr syms start n tail.

  Lemma forward_relay x : forwards x [] -> forwards 10 [x].
  Proof.
    intros Hinner σ slots Hstack.
    have Hfn : σ.(st_fntbl) !! relay_at syms = Some code.
    { rewrite (proj1 Hstack). exact (relay_code _ _ _ _ _ Hlink). }
    pose proof (invoke_code _ _ _ _ _ _ Hlink) as Hentry.
    iIntros "Ht Hready".
    unfold forwards in Hinner. destruct site as [c|].
    - have Hwrap : wrapper_link syms c σ.
      { split; first done. rewrite (proj1 Hstack). exact Hentry. }
      iApply (wp_wrapped_relay choose python ptr syms c fallback δ 10 x w σ _
        eq_refl Hwrap with "Ht").
      iIntros (a b hs d l ht Hpair Hlocal) "Ht".
      pose proof (suspend_relay start σ slots syms _ _ _ _ Hstack Hpair) as Houter.
      pose proof (suspend_wrapper _ _ _ c _ _ _ _ Houter Hlocal) as Hpush.
      iPoseProof (Hinner _ _ Hpush with "Ht Hready") as "Hgo".
      iApply (run_wand with "Hgo"). iIntros (r) "H".
      iDestruct "H" as (u) "[Ht H]". iExists u. iFrame "Ht".
      iDestruct (pop (wrapper_frame c d l) with "H") as (τ Hfree) "H".
      iExists τ. iSplitR; first done. by iApply pop.
    - have Haddr : σ.(st_fntbl) !! invoke_at syms = None.
      { rewrite (proj1 Hstack). exact Hentry. }
      iApply (wp_relay_call choose python ptr syms log_retain fallback δ 10 x w σ _
        eq_refl Hfn Haddr with "Ht").
      iIntros (a b hs Hpair) "Ht".
      pose proof (suspend_relay start σ slots syms _ _ _ _ Hstack Hpair) as Hpush.
      iPoseProof (Hinner _ _ Hpush with "Ht Hready") as "Hgo".
      iApply (run_wand with "Hgo"). iIntros (r) "H".
      iDestruct "H" as (u) "[Ht H]". iExists u. iFrame "Ht". by iApply pop.
  Qed.

  Hypothesis leaf : forwards (next_method fails 0).1 [(next_method fails 0).2].

  Lemma forward_thunk i : i ≤ depth -> forwards (thunk_id i) [].
  Proof.
    induction i as [|i IH]; intros Hle.
    - intros σ slots Hstack. iIntros "Ht Hr".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id 0)
        (next_method fails 0).1 (next_method fails 0).2 (Thunk 0)
        (thunk_code_id depth 0) (w,σ) _ (route_thunk depth 0 Hle) eq_refl with "Ht").
      iIntros "Ht". by iApply (leaf _ _ Hstack with "Ht Hr").
    - intros σ slots Hstack. iIntros "Ht Hr".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id (S i)) 10 (thunk_id i)
        (Thunk (S i)) (thunk_code_id depth (S i)) (w,σ) _
        (route_thunk depth (S i) Hle) eq_refl with "Ht").
      iIntros "Ht".
      by iApply (forward_relay _ (IH ltac:(lia)) _ _ Hstack with "Ht Hr").
  Qed.

  Theorem forward_chain : forwards 13 [10;thunk_id depth].
  Proof.
    intros σ slots Hstack. iIntros "Ht Hr".
    iApply (wp_forward_caller choose api bodies native δ 13 10 (thunk_id depth) Outer 14
      (w,σ) _ eq_refl eq_refl with "Ht").
    iIntros "Ht".
    by iApply (forward_relay _ (forward_thunk _ (Nat.le_refl depth)) _ _ Hstack with "Ht Hr").
  Qed.
End Relay.
