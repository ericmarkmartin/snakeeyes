From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy NativeActivation NativeTable
  NativeReclaim NativeValidity NativeCapacity NativeUnchanged NativeFraming NativeCompletion NativeReserve.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge.
From SnakeEyes.CPython Require Import EchoAdequacy VectorServices DispatchRelayWP NestedStack ReplyService PendingFields.

Local Open Scope nat_scope.

Definition slot_policy := (unit * list nat -> nat -> option addr)%type.
Definition dispatch_with depth fails ptr syms c (pick : slot_policy) reject :=
  open_chain_with depth fails ptr syms (vector_service ptr c pick) reject.
Definition dispatched_program depth fails ptr syms c pick :=
  dispatch_with depth fails ptr syms c pick chain_default.

Record dispatch_installation ptr syms c (pick : slot_policy) (start : state) n tail := {
  relay_installation : full_link syms c pick start;
  echo_installation : ∃ xinc inc, echo_link syms xinc inc start;
  initial_header : ∃ base kind, heap_state_invariant base ∧
    pending_ready ptr c None start.(st_fntbl) base ∧
    alloc_new_blocks base kind [address_of ptr 11] [ref_data n tail] start.(st_heap);
  positive_count : (0 < n)%Z ∧ n ∈ u32;
  header_layout : has_layout_loc (address_of ptr 11) (it_layout u32);
  header_length : 12 ≤ length tail;
  exception_testable : test_bounds ptr c (Raised 7) start
}.

Definition awaiting (start σ : state) next :=
  σ.(st_fntbl) = start.(st_fntbl) ∧ activation start.(st_heap) σ.(st_heap) next.

Lemma awaiting_empty start : awaiting start start (λ φ, φ).
Proof. split; first done. apply no_activation. Qed.

Lemma awaiting_valid ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  heap_state_invariant σ.(st_heap).
Proof.
  intros [_ _ (base & kind & Hbase & Hclear & Ha) _ _ _ _] [_ Ha'].
  exact (activated_valid _ _ _ (alloc_new_blocks_invariant _ _ _ _ _ Ha Hbase) Ha').
Qed.

Lemma awaiting_link ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  full_link syms c pick σ.
Proof.
  intros Hlink [Htable Hact].
  have Hinv := awaiting_valid _ _ _ _ _ _ _ _ _ Hlink (awaiting_empty start).
  exact (full_link_grows _ _ _ _ _ Htable
    (proj1 (activated_extends _ _ _ Hinv Hact)) (relay_installation _ _ _ _ _ _ _ Hlink)).
Qed.

Lemma missing_ready ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  test_bounds ptr c (Raised 7) σ.
Proof.
  intros Hlink [Htable Hact].
  have Hinv := awaiting_valid _ _ _ _ _ _ _ _ _ Hlink (awaiting_empty start).
  destruct (exception_testable _ _ _ _ _ _ _ Hlink) as [Ha|Hb].
  - left. by rewrite Htable.
  - right. exact (growing_bounds _ _ _ _ (activated_extends _ _ _ Hinv Hact) Hb).
Qed.

(* The runtime resolves the unsupported call in the live heap.
   Its exception update must leave every suspended caller able to
   resume and must account for the original reference count bytes. *)
Definition rejected (ptr : pointers nat) c n tail σ (next : return_rule) τ :=
  τ.(st_fntbl) = σ.(st_fntbl) ∧ test_ready ptr c (Raised 7) τ ∧
  next (λ _, bytes_at (address_of ptr 11) (ref_data n tail)) (val_of_loc NULL_loc) τ.

Definition rejection_rule (ptr : pointers nat) c start n tail (reject : chain_fallback) :=
  ∀ σ next log, awaiting start σ next ->
  ∃ code ρ, (∀ plan u, reject 8 [] ((tt,log),σ) plan u <->
      plan = (Raised 7,code) ∧ u = ((tt,log),ρ)) ∧
    completion_safe code ρ (rejected ptr c n tail σ next).

(* A finite witness needs space for the checkers after the leaf.
   The caller reserves the same low allocation records as for Echo. *)
Definition rejection_path start future (reject : chain_fallback) :=
  ∀ σ next log k, awaiting start σ next -> reserve start future σ k ->
  ∃ code ρ τ, reject 8 [] ((tt,log),σ) (Raised 7,code) ((tt,log),ρ) ∧
    completion_run code ρ τ ∧ capacity τ k.

Lemma default_path start future : rejection_path start future chain_default.
Proof.
  intros σ next log k _ (extra & a & _ & _ & _ & Hroom).
  exists None,σ,σ. split; first done. split; first done. by exists a.
Qed.

Lemma default_rejection ptr syms c pick start n tail :
  dispatch_installation ptr syms c pick start n tail ->
  start.(st_fntbl) !! occurred_at c = None ->
  rejection_rule ptr c start n tail chain_default.
Proof.
  intros Hlink Habsent σ next log Hsaved. exists None,σ.
  split.
  { intros [r [e|]] [[s xs] τ]; first by split; [done|intros [H _]; discriminate].
    change (((r = Raised 7 ∧ s = tt) ∧ xs = log) ∧ τ = σ <->
      (r,(None : option runtime_expr)) = (Raised 7,None) ∧
        (s,xs,τ) = (tt,log,σ)).
    by split; [intros [[[-> ->] ->] ->]|intros [[= ->] [= -> -> ->]]]. }
  split; first done.
  split.
  { split; first exact (missing_ready _ _ _ _ _ _ _ _ _ Hlink Hsaved).
    left. by rewrite (proj1 Hsaved). }
  destruct Hlink as [_ _ (base & kind & Hbase & Hclear & Ha) _ _ _ _].
  exact (activation_unchanged _ _ _ _ _ _ _ _ Hbase Ha (proj2 Hsaved)).
Qed.

(* Observe the immediate result at Echo's exit, then use the same
   ownership proof to observe the count after the pending C returns. *)
Lemma dispatched_echo ptr syms c pick start n tail σ next :
  dispatch_installation ptr syms c pick start n tail -> awaiting start σ next ->
  let arg := address_of ptr 11 in
  let result := counted_result arg n tail in
  adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc arg)) σ
    (λ v τ, τ.(st_fntbl) = σ.(st_fntbl) ∧ result v τ ∧ next result v τ ∧
      test_ready ptr c (Returned 11) τ).
Proof.
  intros Hinstall Hwaiting.
  have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ Hinstall Hwaiting.
  revert Hinstall Hwaiting.
  intros [_ (xinc & inc & Hlink) (base & kind & Hbase & Hclear & Ha) [Hpos Hn] Hl Hlen _]
    [Hfn Hsaved] arg result.
  have Hcode : echo_link syms xinc inc σ by rewrite /echo_link Hfn.
  apply adequate_table.
  suff H : adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc arg)) σ
      (λ v τ, result v τ ∧ next result v τ ∧ extends_heap base τ.(st_heap)).
  { destruct (adequate_valid _ _ _ Hvalid H) as [Hpost Hsafe].
    constructor; last done. intros rest τ v Hsteps.
    destruct (Hpost _ _ _ Hsteps) as (Hinv & Hres & Hafter & Hgrow).
    split; first done. split; first done. split.
    - right.
      destruct Hres as (_ & (data & Hd & Hb) & _).
      have Hne : data ≠ [] by intros ->; discriminate.
      exact (proj2 (readable_pointer _ _ _ Hinv Hb Hne)).
    - have Htable : τ.(st_fntbl) = σ.(st_fntbl) := execution_table _ _ Hsteps.
      rewrite Htable Hfn. exact (pending_grows _ _ _ _ _ _ Hgrow Hclear). }
  eapply (framed_observations nativeΣ); [exact Hbase|exact Ha|exact Hsaved|].
  intros G. iIntros "[(Hbytes & _) _] Htable".
  by iApply (wp_echo_observe _ _ _ _ _ _ _ Hcode Hpos Hn (object_non_null ptr 11) Hl Hlen
    with "Htable Hbytes").
Qed.
