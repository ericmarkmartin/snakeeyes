From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram
  StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn
  NativeInitialize NativeFallback NativeClosed NativeWitness NativeSegment NativeExecute.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution
  CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import NoArgsSteps NoArgsRelay NestedBinding.

Local Open Scope nat_scope.

(* The walker supplies two slots per active C frame and a final
   list for the closed C invocation. The proofs for completed calls
   use the same dispatch rules and pending return frames as the WP. *)
Definition wrapper_slots (site : option noargs_sites) : Type :=
  match site with Some _ => nat -> loc * loc | None => unit end.

Section Walk.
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

  Definition plan f xs :=
    ∀ σ slots, suspended start σ slots ->
    checked (λ τ, call m f xs (w,σ) result (w,τ)).

  Definition close_echo (H : fails = false) (fuel : nat) (supply : list loc) : plan 15 [11].
  Proof.
    intros σ slots Hstack.
    pose (e := Call (Val (fn_loc (echo_at syms))) (Val <$> pair_values NULL_loc object)).
    destruct (execute fuel supply e σ) as [r Hr|]; last exact Rejected.
    refine (Accepted r.(final) _).
    pose proof (finished _ _ _ (original_segment _ _ _ _ Hr)) as Hpath.
    pose proof (inner_safe _ _ _ _ _ _ _ link Hstack) as Hsafe.
    destruct (native_path_result _ _ _ _ _ Hsafe Hpath) as (hs & Hfree & Hv & _).
    rewrite Hv in Hpath.
    have Heq : nested_result fails = Returned 11 by rewrite /nested_result H.
    rewrite Heq.
    exact (path_run choose python ptr (method_entry ptr syms)
      (chain_imports ptr syms site) (keep_c fallback) (to_rtexpr e) σ w (Returned 11) r.(final) Hpath).
  Defined.

  Definition close_error (H : fails = true) : plan 8 [].
  Proof.
    intros σ slots Hstack. refine (Accepted σ _).
    rewrite (call_selected m 8 [] (w,σ) OtherEntry eq_refl)
      (unavailable_run choose python ptr (method_entry ptr syms)
        (chain_imports ptr syms site) fallback). by rewrite /nested_result H.
  Defined.

  Definition enclose x (i : nat) (a b : loc) (extra : wrapper_slots site) (inner : plan x []) : plan 10 [x].
  Proof.
    intros σ slots Hstack.
    destruct (slots_aligned [a;b] [void*;void*]) as [_ Hl|]; last exact Rejected.
    destruct (stack_slots σ.(st_heap) [a;b] (pair_values NULL_loc (address_of ptr x)))
      as [hs Ha|]; last exact Rejected.
    pose (Hpair := (conj Hl Ha : pair_storage code NULL_loc (address_of ptr x) σ a b hs)).
    pose (Hpush := suspend_relay _ _ _ _ _ _ _ _ Hstack Hpair).
    unfold plan in inner. destruct site as [c|].
    - change (nat -> loc * loc)%type in extra. pose (d := (extra i).1). pose (l := (extra i).2).
      destruct (slots_aligned [d;l] [void*;void*]) as [_ Haligned|]; last exact Rejected.
      destruct (stack_slots hs [l;d] [poison_ptr;object_value ptr x])
        as [hv Halloc|]; last exact Rejected.
      assert (Hlocal : local_pair (entry_state σ hs) d l (address_of ptr x) poison_ptr hv).
      { inversion Haligned as [|? ? ? ? Hd Hrest]; subst. inversion Hrest; subst.
        by split; last split. }
      pose (Hw := local_written _ _ _ _ (thread_ptr c) _ Hlocal).
      pose (Hinside := suspend_wrapper _ _ _ c _ _ _ _ Hpush Hw).
      destruct (inner (entry_state σ (initialized c hv l)) _ Hinside) as [mid Hrun|];
        last exact Rejected.
      destruct (pop_slots mid.(st_heap) (rf_locs (wrapper_frame c d l))) as [hb Hb|];
        last exact Rejected.
      destruct (pop_slots hb (rf_locs (frame a b))) as [ht Hfree|]; last exact Rejected.
      refine (Accepted (entry_state mid ht) _).
      have Hwrap : wrapper_link syms c σ.
      { unfold wrapper_link. rewrite (proj1 Hstack).
        exact (conj (relay_code _ _ _ _ _ link) (invoke_code _ _ _ _ _ _ link)). }
      exact (run_wrapped_relay choose python ptr syms c fallback 10 x w σ a b hs d l hv
        result w mid (entry_state mid hb) (entry_state mid ht) eq_refl Hwrap Hpair Hlocal Hrun
        (conj Hb eq_refl) (conj Hfree eq_refl)).
    - destruct (inner _ _ Hpush) as [mid Hrun|]; last exact Rejected.
      destruct (pop_slots mid.(st_heap) (rf_locs (frame a b))) as [ht Hfree|]; last exact Rejected.
      refine (Accepted (entry_state mid ht) _).
      have Hfn : σ.(st_fntbl) !! relay_at syms = Some code.
      { rewrite (proj1 Hstack). exact (relay_code _ _ _ _ _ link). }
      have Haddr : σ.(st_fntbl) !! invoke_at syms = None.
      { rewrite (proj1 Hstack). exact (invoke_import _ _ _ _ _ link). }
      rewrite (call_selected (stack_semantics (chain_program depth fails ptr syms None))
        10 [x] (w,σ) (NativeEntry Relay) eq_refl).
      apply (proj2 (execute_relay_at choose python ptr syms log_retain fallback
        10 x w σ result w _ Hfn Haddr)).
      exists a,b,hs,mid. split; first done. split; first done. by split.
  Defined.

  Definition redirect f xs g ys
      (H : ∀ σ r τ, call m f xs σ r τ <-> call m g ys σ r τ)
      (sub : plan g ys) : plan f xs.
  Proof.
    intros σ slots Hstack. destruct (sub σ slots Hstack) as [τ Hr|]; last exact Rejected.
    exact (Accepted τ (proj2 (H _ _ _) Hr)).
  Defined.

  Variable fuel : nat.
  Variable supply : list loc.
  Variable reserve : nat -> loc * loc.

  Variable extra : wrapper_slots site.

  Definition surround x i :=
    enclose x i (reserve i).1 (reserve i).2 extra.

  (* The failing program uses one additional relay to invoke object 8.
     Only the successful program consumes the final Echo locations. *)
  Definition last_call f (H : fails = f) : plan (next_method f 0).1 [(next_method f 0).2].
  Proof.
    destruct f.
    - exact (surround 8 (S depth) (close_error H)).
    - exact (close_echo H fuel supply).
  Defined.

  Fixpoint choose_thunk (i : nat) (H : i ≤ depth) {struct i} : plan (thunk_id i) [].
  Proof.
    destruct i as [|i].
    - exact (redirect _ _ _ _ (λ σ r τ, nested_thunk depth fails api native 0 σ r τ H)
        (last_call fails eq_refl)).
    - exact (redirect _ _ 10 [thunk_id i]
        (λ σ r τ, nested_thunk depth fails api native (S i) σ r τ H)
        (surround _ i (choose_thunk i ltac:(lia)))).
  Defined.

  Definition checked_chain :=
    redirect 13 [10;thunk_id depth] 10 [thunk_id depth] (nested_outer depth fails api native)
      (surround _ depth (choose_thunk depth (Nat.le_refl depth)))
      start [] (suspend_empty start).

  Definition completes :=
    if checked_chain is Accepted _ _ then true else false.

  Theorem completed_chain :
    completes = true ->
    ∃ τ, stack_terminates p (Dispatching 13 [10;thunk_id depth] []) ((w,start),None)
      result (w,τ).
  Proof.
    unfold completes. destruct checked_chain as [τ Hr|]; last discriminate.
    intros _. exists τ. by apply call_termination.
  Qed.

  Definition reaches_heap (h : heap_state) :=
    match checked_chain with
    | Accepted τ _ => τ.(st_heap) = h
    | Rejected => False
    end.

  Theorem completed_heap h :
    reaches_heap h ->
    ∃ τ, stack_terminates p (Dispatching 13 [10;thunk_id depth] []) ((w,start),None)
      result (w,τ) ∧ τ.(st_heap) = h.
  Proof.
    unfold reaches_heap. destruct checked_chain as [τ Hr|]; last done.
    intros Heq. exists τ. split; last exact Heq. by apply call_termination.
  Qed.
End Walk.
