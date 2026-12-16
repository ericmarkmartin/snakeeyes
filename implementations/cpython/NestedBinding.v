From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Interop NativeExamples Participants.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeAdequacy
  NativeStackStorage NativeInitialize.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection NestedExecution.
From SnakeEyes.CPython Require Import EchoAdequacy EchoFrames NoArgsSteps NoArgsRelay.

Local Open Scope nat_scope.

(* The public import and its installed wrapper use the same Python
   registry. Only the native import relation and the table change. *)
Definition chain_imports ptr syms (site : option noargs_sites) :=
  match site with
  | None => method_import ptr syms log_retain
  | Some c => dispatch_import (W:=unit*list nat) ptr c
  end.

Definition chain_native ptr syms site :=
  caesium_participant ptr (method_entry ptr syms) (chain_imports ptr syms site)
    (extended_fallback (Aux:=list nat) (reject_call (W:=unit) 7)).

Definition chain_program depth fails ptr syms site :=
  mixed (method_select (Aux:=list nat) (route_at depth))
    (frame_participant (extended_api (Aux:=list nat) nested_api) (nested_bodies depth fails))
    (chain_native ptr syms site).

Record counted_link_at (site : option noargs_sites) (ptr : pointers nat) (syms : symbols) (start : state) (n : Z) (tail : val) := {
  relay_code : start.(st_fntbl) !! relay_at syms = Some (method_body syms Relay);
  invoke_code :
    match site with
    | None => start.(st_fntbl) !! invoke_at syms = None
    | Some c => start.(st_fntbl) !! invoke_at syms = Some (wrapper c) ∧
        start.(st_fntbl) !! get_at c = None ∧ start.(st_fntbl) !! vector_at c = None
    end;
  echo_code : ∃ xinc inc, echo_link syms xinc inc start;
  echo_header : ∃ base kind, heap_state_invariant base ∧
    alloc_new_blocks base kind [address_of ptr 11] [ref_data n tail] start.(st_heap);
  count_valid : (0 < n)%Z ∧ n ∈ u32;
  count_aligned : has_layout_loc (address_of ptr 11) (it_layout u32);
  count_space : 12 ≤ length tail
}.

Definition counted_link := counted_link_at None.
Arguments relay_code {site} _ _ _ _ _ _.

Lemma invoke_import ptr syms start n tail :
  counted_link ptr syms start n tail -> start.(st_fntbl) !! invoke_at syms = None.
Proof. apply (invoke_code None ptr syms start n tail). Qed.

Definition suspended (start σ : state) slots :=
  σ.(st_fntbl) = start.(st_fntbl) ∧ stacked start.(st_heap) σ.(st_heap) slots.

Lemma suspend_empty start : suspended start start [].
Proof. split; first done. constructor. Qed.

Lemma suspend_relay start σ slots syms p a b hs :
  suspended start σ slots ->
  pair_storage (method_body syms Relay) NULL_loc p σ a b hs ->
  suspended start (entry_state σ hs)
    (rf_locs (pair_frame (method_body syms Relay) a b) ++ slots).
Proof.
  intros [Hfn Hstack] Hpair. split; first done. by eapply stacked_pair.
Qed.

Lemma suspend_wrapper start σ slots c p d l hs :
  suspended start σ slots ->
  local_pair σ d l p (val_of_loc (thread_ptr c)) hs ->
  suspended start (entry_state σ hs) (rf_locs (wrapper_frame c d l) ++ slots).
Proof.
  intros [Hfn Hstack] Hslots. split; first done.
  exact (local_stacked _ _ _ _ _ _ _ _ Hstack Hslots).
Qed.

Theorem inner_safe {site} ptr syms start n tail σ slots :
  counted_link_at site ptr syms start n tail -> suspended start σ slots ->
  adequate (Λ:=c_lang) NotStuck
    (invoke_c (echo_at syms) (pair_values NULL_loc (address_of ptr 11))) σ
    (unwinds slots (counted_result (address_of ptr 11) n tail)).
Proof.
  intros [_ _ (xinc & inc & Hlink) (base & kind & Hbase & Ha) [Hpos Hn] Hl Ht] [Hfn Hstack].
  have Hcode : echo_link syms xinc inc σ by rewrite /echo_link Hfn.
  apply (echo_stacked _ _ _ _ _ _ _ _ _ _ _ Hcode Hbase Ha Hstack Hpos Hn);
    [apply object_non_null|done|done].
Qed.
