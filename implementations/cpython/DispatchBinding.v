From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy NativeActivation NativeTable.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge.
From SnakeEyes.CPython Require Import EchoAdequacy VectorServices DispatchRelayWP NestedStack.

Local Open Scope nat_scope.

Definition slot_policy := (unit * list nat -> nat -> option addr)%type.
Definition dispatched_program depth fails ptr syms c (pick : slot_policy) :=
  open_chain depth fails ptr syms (vector_service ptr c pick).

Record dispatch_installation ptr syms c (pick : slot_policy) (start : state) n tail := {
  relay_installation : full_link syms c pick start;
  echo_installation : ∃ xinc inc, echo_link syms xinc inc start;
  initial_header : ∃ base kind, heap_state_invariant base ∧
    alloc_new_blocks base kind [address_of ptr 11] [ref_data n tail] start.(st_heap);
  positive_count : (0 < n)%Z ∧ n ∈ u32;
  header_layout : has_layout_loc (address_of ptr 11) (it_layout u32);
  header_length : 12 ≤ length tail
}.

Definition awaiting (start σ : state) next :=
  σ.(st_fntbl) = start.(st_fntbl) ∧ activation start.(st_heap) σ.(st_heap) next.

Lemma awaiting_empty start : awaiting start start (λ φ, φ).
Proof. split; first done. apply no_activation. Qed.

Lemma awaiting_valid ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  heap_state_invariant σ.(st_heap).
Proof.
  intros [_ _ (base & kind & Hbase & Ha) _ _ _] [_ Ha'].
  exact (activated_valid _ _ _ (alloc_new_blocks_invariant _ _ _ _ _ Ha Hbase) Ha').
Qed.

(* Observe the immediate result at Echo's exit, then use the same
   ownership proof to observe the count after the pending C returns. *)
Lemma dispatched_echo ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  let arg := address_of ptr 11 in
  let result := counted_result arg n tail in
  adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc arg)) σ
    (λ v τ, τ.(st_fntbl) = σ.(st_fntbl) ∧ result v τ ∧ next result v τ).
Proof.
  intros [_ (xinc & inc & Hlink) (base & kind & Hbase & Ha) [Hpos Hn] Hl Hlen]
    [Hfn Hsaved] arg result.
  have Hcode : echo_link syms xinc inc σ by rewrite /echo_link Hfn.
  apply adequate_table.
  eapply (activation_observations nativeΣ); [exact Hbase|exact Ha|exact Hsaved|].
  intros G. iIntros "[(Hbytes & _) _] Htable".
  by iApply (wp_echo_observe _ _ _ _ _ _ _ Hcode Hpos Hn (object_non_null ptr 11) Hl Hlen
    with "Htable Hbytes").
Qed.
