From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram
  StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn
  NativeClosed NativeWitness NativeSegment NativeExecute.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution
  CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import NestedBinding.

Local Open Scope nat_scope.

(* The walker supplies a pair of stack locations per relay and a final
   list for the closed C invocation. The proofs for completed calls
   use the same dispatch rules and pending return frames as the WP. *)
Section Walk.
  Variable depth : nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable link : counted_link ptr syms start n tail.
  Variable log : list nat.
  Local Notation p := (nested_methods depth false ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation bodies := (nested_bodies depth false).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (methods ptr syms log_retain fallback).
  Local Notation code := (method_body syms Relay).
  Local Notation frame a b := (pair_frame code a b).
  Local Notation result := (Returned 11).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).

  Definition plan f xs :=
    ∀ σ slots, suspended start σ slots ->
    checked (λ τ, call m f xs (w,σ) result (w,τ)).

  Definition close_echo (fuel : nat) (supply : list loc) : plan 15 [11].
  Proof.
    intros σ slots Hstack.
    pose (e := Call (Val (fn_loc (echo_at syms))) (Val <$> pair_values NULL_loc object)).
    destruct (execute fuel supply e σ) as [r Hr|]; last exact Rejected.
    refine (Accepted r.(final) _).
    pose proof (finished _ _ _ Hr) as Hpath.
    pose proof (inner_safe _ _ _ _ _ _ _ link Hstack) as Hsafe.
    destruct (native_path_result _ _ _ _ _ Hsafe Hpath) as (hs & Hfree & Hv & _).
    rewrite Hv in Hpath.
    exact (path_run choose python ptr (method_entry ptr syms)
      (method_import ptr syms log_retain) fallback (to_rtexpr e) σ w result r.(final) Hpath).
  Defined.

  Definition enclose x (a b : loc) (inner : plan x []) : plan 10 [x].
  Proof.
    intros σ slots Hstack.
    destruct (slots_aligned [a;b] [void*;void*]) as [_ Hl|]; last exact Rejected.
    destruct (stack_slots σ.(st_heap) [a;b] (pair_values NULL_loc (address_of ptr x)))
      as [hs Ha|]; last exact Rejected.
    pose (Hpair := (conj Hl Ha : pair_storage code NULL_loc (address_of ptr x) σ a b hs)).
    destruct (inner _ _ (suspend_relay _ _ _ _ _ _ _ _ Hstack Hpair)) as [mid Hrun|];
      last exact Rejected.
    destruct (pop_slots mid.(st_heap) (rf_locs (frame a b))) as [ht Hfree|]; last exact Rejected.
    refine (Accepted (entry_state mid ht) _).
    have Hfn : σ.(st_fntbl) !! relay_at syms = Some code.
    { rewrite (proj1 Hstack). exact (relay_code _ _ _ _ _ link). }
    have Haddr : σ.(st_fntbl) !! invoke_at syms = None.
    { rewrite (proj1 Hstack). exact (invoke_import _ _ _ _ _ link). }
    rewrite (call_selected m 10 [x] (w,σ) (NativeEntry Relay) eq_refl).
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

  Fixpoint choose_thunk (i : nat) (H : i ≤ depth) {struct i} : plan (thunk_id i) [].
  Proof.
    destruct i as [|i].
    - exact (redirect _ _ 15 [11] (λ σ r τ, nested_thunk depth false api native 0 σ r τ H)
        (close_echo fuel supply)).
    - exact (redirect _ _ 10 [thunk_id i]
        (λ σ r τ, nested_thunk depth false api native (S i) σ r τ H)
        (enclose _ (reserve i).1 (reserve i).2 (choose_thunk i ltac:(lia)))).
  Defined.

  Definition checked_chain :=
    redirect 13 [10;thunk_id depth] 10 [thunk_id depth] (nested_outer depth false api native)
      (enclose _ (reserve depth).1 (reserve depth).2 (choose_thunk depth (Nat.le_refl depth)))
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
