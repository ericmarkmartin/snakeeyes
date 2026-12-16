From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy
  NativeStackStorage NativeStackAdequacy.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge.
From SnakeEyes.CPython Require Import EchoAdequacy.

Local Open Scope Z_scope.

(* The allocation under the object may include other live objects or
   the history of previously retired slots. The pending stack can have
   any number of C callers. *)
Theorem echo_stacked syms xinc inc σ base kind p n tail start slots :
  echo_link syms xinc inc σ ->
  heap_state_invariant base ->
  alloc_new_blocks base kind [p] [ref_data n tail] start ->
  stacked start σ.(st_heap) slots ->
  0 < n -> n ∈ u32 -> p ≠ NULL_loc -> has_layout_loc p (it_layout u32) ->
  (12 ≤ length tail)%nat ->
  adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc p))
    σ (unwinds slots (counted_result p n tail)).
Proof.
  intros Hlink Hbase Ha Hstack Hpos Hn Hp Hlayout Hlen.
  eapply (stacked_adequacy nativeΣ); [exact Hbase|exact Ha|exact Hstack|].
  intros G. iIntros "[(Hbytes & _) _] Htable".
  by iApply (wp_echo_observe _ _ _ _ _ _ _ Hlink Hpos Hn Hp Hlayout Hlen with "Htable Hbytes").
Qed.

Corollary echo_with_history syms xinc inc σ base kind p n tail :
  echo_link syms xinc inc σ ->
  heap_state_invariant base ->
  alloc_new_blocks base kind [p] [ref_data n tail] σ.(st_heap) ->
  0 < n -> n ∈ u32 -> p ≠ NULL_loc -> has_layout_loc p (it_layout u32) ->
  (12 ≤ length tail)%nat ->
  adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc p))
    σ (counted_result p n tail).
Proof.
  intros Hlink Hbase Ha Hpos Hn Hp Hlayout Hlen.
  destruct (echo_stacked _ _ _ _ _ _ _ _ _ _ _ Hlink Hbase Ha (StackBase _)
    Hpos Hn Hp Hlayout Hlen) as [Hpost Hsafe].
  constructor; last done. intros rest τ v Hrun. apply unwinds_nil. by eapply Hpost.
Qed.
