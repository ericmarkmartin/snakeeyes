From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeCells NativeLend NativeAdequacy
  NativeReserve NativeSegment.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoPath NestedInstance WrappedInstance
  ExceptionCode NoArgsSteps VectorServices MaskService ReplyService ThreadSupply
  DispatchHeap DispatchBinding DispatchLink DispatchRelayWP DispatchInstance DispatchProfile
  NestedStack.

Local Open Scope Z_scope.

(* In the sequential target a global cell stands for the current
   thread's TLS slot. It lives outside the Python object handles. *)
Definition tls_here : loc := (ProvAlloc (Some 2),832).
Definition tls_bytes := val_of_loc (thread_ptr sites_here).
Definition tls_base :=
  {| hs_heap := heap_alloc 832 tls_bytes 2 class_header.(hs_heap);
     hs_allocs := <[2 := Allocation 832 8 true GlobalAlloc]> class_header.(hs_allocs) |}.

Lemma tls_allocation : alloc_new_block class_header GlobalAlloc tls_here tls_bytes tls_base.
Proof.
  refine (AllocNewBlock class_header tls_here 2 GlobalAlloc tls_bytes _ _ _ _).
  - done.
  - done.
  - done.
  - intros p Hp. change (832 ≤ p < 832 + 8) in Hp.
    unfold class_header. cbn [hs_heap]. unfold heap_alloc.
    rewrite heap_update_lookup_not_in_range; first apply lookup_empty.
    change (p < 1024 ∨ 1024 + 16 ≤ p). lia.
Qed.

Lemma tls_prior : prior_storage tls_base.
Proof.
  constructor.
  - exact (alloc_new_block_invariant _ _ _ _ _ tls_allocation (class_valid true)).
  - apply below_insert; first done. exact (prior_below _ (class_prior true)).
  - done.
Qed.

Definition thread_table :=
  {| st_heap := argument_heap tls_base 1;
     st_fntbl := <[160 := impl__PyThreadState_GET tls_here]> checked_start.(st_fntbl) |}.

Lemma installed_thread : thread_link sites_here thread_table.
Proof.
  right. exists tls_here,0%nat. split; first done. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
  - refine (kept_bytes _ _ _ _ _
      (allocating_cells _ _ _ _ _ (argument_allocation _ tls_prior)) _).
    exact (allocated_bytes tls_here tls_bytes 2 class_header.(hs_heap) eq_refl).
Qed.

Lemma thread_installation direct :
  dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
    thread_table 1 nested_tail.
Proof.
  destruct (linked_installation true true direct) as [_ _ _ Hv Hl Hsize _].
  constructor.
  - have Hget : thread_link (public_sites dispatch_sites) thread_table by apply installed_thread.
    have Hcheck : reply_link dispatch_sites thread_table.
    { right. exists checker_symbols. repeat split. by left. }
    unfold full_link, relay_ready, dispatch_link, dispatch_link_with. repeat split; try done; try reflexivity.
    all: try by right.
    all: unfold slot_choice in *; repeat case_match; simplify_eq; done.
  - exists 128,144. repeat split.
  - exists tls_base,HeapAlloc. split; first apply tls_prior.
    split; [by left|apply argument_allocation, tls_prior].
  - exact Hv.
  - exact Hl.
  - exact Hsize.
  - right. exists 3,(Allocation 1024 16 true HeapAlloc). by vm_compute; repeat split.
Qed.

Definition thread_end :=
  {| st_heap := argument_result tls_base; st_fntbl := thread_table.(st_fntbl) |}.

Lemma thread_leaf :
  advances (to_rtexpr echo_expr) thread_table (of_val (val_of_loc (handle 11))) thread_end.
Proof.
  refine (exact_segment _ _ (echo_trial 20 thread_table) _ thread_end _ eq_refl).
  vm_compute. repeat split.
Qed.

Definition thread_profile : dispatch_profile thread_table :=
  {| profile_link := thread_installation;
     profile_reject := chain_default;
     profile_failure := default_rejection _ _ _ _ _ _ _ (thread_installation (λ _ _,false)) eq_refl;
     profile_leaf := λ _, thread_end;
     profile_error_steps := default_path _ _;
     profile_steps := thread_leaf;
     profile_reserve := λ _ k, argument_reserve _ thread_table k tls_prior eq_refl |}.
