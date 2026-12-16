From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram
  StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn
  NativeInitialize NativeFallback NativeClosed NativeSegment NativeExtension NativeAdequacy
  NativeStackStorage NativeUnchanged NativeReserve.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution
  CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import NoArgsSteps NoArgsRelay NestedBinding EchoAdequacy.

Local Open Scope nat_scope.

(* A relay and an installed wrapper each consume one pair of pointer
   slots. An imported call has no wrapper frame in the program. *)
Definition pairs_per_relay (site : option noargs_sites) :=
  match site with Some _ => 2 | None => 1 end.

Definition stack_pairs site (depth : nat) (fails : bool) :=
  pairs_per_relay site * (if fails then S (S depth) else S depth).

Section Realization.
  Variable depth : nat.
  Variable fails : bool.
  Variable site : option noargs_sites.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable link : counted_link_at site ptr syms start n tail.
  Variable log : list nat.
  Local Notation p := (chain_program depth fails ptr syms site).
  Local Notation m := (stack_semantics p).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (chain_native ptr syms site).
  Local Notation code := (method_body syms Relay).
  Local Notation frame a b := (pair_frame code a b).
  Local Notation result := (nested_result fails).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).

  Variable target : state.
  Local Notation enough := (reserve start target.(st_heap)).
  Local Notation echo := (invoke_c (echo_at syms) (pair_values NULL_loc object)).
  Hypothesis leaf :
    fails = false -> advances echo start (of_val (val_of_loc object)) target.

  Definition returns_after slots σ :=
    if fails then unwinds slots (λ _, bytes_at object (ref_data n tail)) VOID σ
    else unwinds slots (counted_result object n tail) (val_of_loc object) σ.

  Definition realizes f xs k :=
    ∀ σ slots, suspended start σ slots -> enough σ k ->
    ∃ τ, call m f xs (w,σ) result (w,τ) ∧ returns_after slots τ.

  Lemma pop_return rf slots σ :
    returns_after (rf_locs rf ++ slots) σ ->
    ∃ τ, released rf σ τ ∧ returns_after slots τ.
  Proof. unfold returns_after. destruct fails; apply unwind_frame. Qed.

  Lemma realizes_echo : fails = false -> realizes 15 [11] 0.
  Proof.
    intros H σ slots Hstack (extra & a & -> & Hsep & _).
    have Hpath := replay_path _ _ _ _ _ (leaf H) Hsep.
    have Hsafe := inner_safe _ _ _ _ _ _ _ link Hstack.
    exists (with_caller target extra). split.
    - have Heq : nested_result fails = Returned 11 by rewrite /nested_result H.
      rewrite Heq. exact (path_run choose python ptr (method_entry ptr syms)
        (chain_imports ptr syms site) fallback echo (with_caller start extra)
        w (Returned 11) (with_caller target extra) Hpath).
    - rewrite /returns_after H. exact (native_path_result _ _ _ _ _ Hsafe Hpath).
  Qed.

  Lemma realizes_error : fails = true -> realizes 8 [] 0.
  Proof.
    intros H σ slots Hstack _. exists σ. split.
    - rewrite (call_selected m 8 [] (w,σ) OtherEntry eq_refl)
        (unavailable_run choose python ptr (method_entry ptr syms)
          (chain_imports ptr syms site) fallback). by rewrite /nested_result H.
    - rewrite /returns_after H. destruct link as [_ _ _ (base & kind & Hbase & Ha) _ _ _].
      exact (release_unchanged _ _ _ _ _ _ _ _ Hbase Ha (proj2 Hstack)).
  Qed.

  Lemma realizes_relay x k :
    realizes x [] k -> realizes 10 [x] (pairs_per_relay site + k).
  Proof.
    intros Hinner σ slots Hstack Hspace.
    unfold realizes in Hinner. destruct site as [c|].
    - destruct (reserve_arguments _ _ code NULL_loc (address_of ptr x) _ (S k) eq_refl Hspace)
        as (a & b & hs & Hpair & Hmore).
      have Hpush := suspend_relay _ _ _ _ _ _ _ _ Hstack Hpair.
      destruct (reserve_local _ _ _ _ (thread_ptr c) (address_of ptr x) Hmore)
        as (d & l & hv & Hlocal & Hroom).
      have Hw := local_written _ _ _ _ (thread_ptr c) _ Hlocal.
      have Hinside := suspend_wrapper _ _ _ c _ _ _ _ Hpush Hw.
      destruct (Hinner _ _ Hinside Hroom) as (mid & Hrun & Hpop).
      destruct (pop_return _ _ _ Hpop) as (back & Hb & Hrest).
      destruct (pop_return _ _ _ Hrest) as (τ & Hfree & Hdone).
      exists τ. split; last done.
      have Hwrap : wrapper_link syms c σ.
      { unfold wrapper_link. rewrite (proj1 Hstack).
        exact (conj (relay_code _ _ _ _ _ link) (invoke_code _ _ _ _ _ _ link)). }
      exact (run_wrapped_relay choose python ptr syms c fallback 10 x w σ a b hs d l hv
        result w mid back τ eq_refl Hwrap Hpair Hlocal Hrun Hb Hfree).
    - destruct (reserve_arguments _ _ code NULL_loc (address_of ptr x) _ k eq_refl Hspace)
        as (a & b & hs & Hpair & Hmore).
      have Hpush := suspend_relay _ _ _ _ _ _ _ _ Hstack Hpair.
      destruct (Hinner _ _ Hpush Hmore) as (mid & Hrun & Hpop).
      destruct (pop_return _ _ _ Hpop) as (τ & Hfree & Hdone).
      exists τ. split; last done.
      have Hfn : σ.(st_fntbl) !! relay_at syms = Some code.
      { rewrite (proj1 Hstack). exact (relay_code _ _ _ _ _ link). }
      have Haddr : σ.(st_fntbl) !! invoke_at syms = None.
      { rewrite (proj1 Hstack). exact (invoke_import _ _ _ _ _ link). }
      rewrite (call_selected (stack_semantics (chain_program depth fails ptr syms None))
        10 [x] (w,σ) (NativeEntry Relay) eq_refl).
      apply (proj2 (execute_relay_at choose python ptr syms log_retain fallback
        10 x w σ result w _ Hfn Haddr)).
      exists a,b,hs,mid. by split; last split.
  Qed.

  Lemma realizes_redirect f xs g ys k :
    (∀ σ r τ, call m f xs σ r τ <-> call m g ys σ r τ) ->
    realizes g ys k -> realizes f xs k.
  Proof.
    intros Hsub Hrun σ slots Hstack Hspace.
    destruct (Hrun σ slots Hstack Hspace) as (τ & Hr & Hpost).
    exists τ. by rewrite Hsub.
  Qed.

  Definition remaining i := pairs_per_relay site * (if fails then S i else i).

  Lemma realizes_last f (H : fails = f) :
    realizes (next_method f 0).1 [(next_method f 0).2]
      (pairs_per_relay site * (if f then 1 else 0)).
  Proof.
    destruct f.
    - rewrite Nat.mul_1_r -[pairs_per_relay site]Nat.add_0_r.
      exact (realizes_relay 8 0 (realizes_error H)).
    - rewrite Nat.mul_0_r. by apply realizes_echo.
  Qed.

  Lemma realizes_thunk i : i ≤ depth -> realizes (thunk_id i) [] (remaining i).
  Proof.
    induction i as [|i IH]; intros Hi.
    - exact (realizes_redirect _ _ _ _ _ (λ σ r τ, nested_thunk depth fails api native 0 σ r τ Hi)
        (realizes_last fails eq_refl)).
    - have -> : remaining (S i) = pairs_per_relay site + remaining i.
      { unfold remaining. destruct fails; rewrite Nat.mul_succ_r; lia. }
      exact (realizes_redirect _ _ _ _ _
        (λ σ r τ, nested_thunk depth fails api native (S i) σ r τ Hi)
        (realizes_relay _ _ (IH ltac:(lia)))).
  Qed.

  Theorem realizes_chain :
    enough start (stack_pairs site depth fails) ->
    ∃ τ, stack_terminates p (Dispatching 13 [10;thunk_id depth] []) ((w,start),None)
      result (w,τ) ∧ returns_after [] τ.
  Proof.
    intros Hroom.
    have Hrun := realizes_redirect _ _ _ _ _ (nested_outer depth fails api native)
      (realizes_relay _ _ (realizes_thunk depth (Nat.le_refl depth))).
    have Heq : stack_pairs site depth fails = pairs_per_relay site + remaining depth.
    { unfold stack_pairs, remaining. destruct fails; rewrite Nat.mul_succ_r; lia. }
    rewrite Heq in Hroom.
    destruct (Hrun start [] (suspend_empty start) Hroom) as (τ & Hcall & Hpost).
    exists τ. split; last done. by apply call_termination.
  Qed.
End Realization.
