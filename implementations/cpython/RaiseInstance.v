From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoPath NestedInstance WrappedInstance
  ExceptionCode NoArgsSteps VectorServices MaskService ReplyService ThreadSupply
  OccurrenceLabels OccurrenceService CheckCallFrame PendingFields
  DispatchHeap DispatchBinding DispatchLink DispatchRelayWP DispatchInstance DispatchProfile
  ThreadInstance ThreadStorage IndicatorInstance RaiseCompletion RaiseResolution RaisePath.

Local Open Scope Z_scope.

(* The installation can add helpers above the last reader address,
   including their own private dependencies. The original imports
   below it must stay unbound. *)
Definition keeps_readers (σ : state) :=
  σ.(st_heap) = full_heap ∧
  ∀ a, a ≤ 368 -> σ.(st_fntbl) !! a = indicator_table.(st_fntbl) !! a.

Lemma reader_installation σ direct :
  keeps_readers σ ->
  dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
    σ 1 nested_tail.
Proof.
  intros [Hheap Hfn].
  destruct (indicator_installation direct) as [_ _ Hheader Hv Hl Hsize _].
  constructor.
  - have Hget : thread_link (public_sites dispatch_sites) σ.
    { right. exists tls_here,0%nat. split; first by rewrite Hfn.
      split; last by rewrite Hheap; exact tls_kept.
      unfold has_layout_loc, aligned_to. case_match; last done. by exists 104. }
    have Hcheck : reply_link dispatch_sites σ.
    { right. exists checker_symbols. split; first by rewrite Hfn.
      split; first done. right. exists 368. split; by rewrite Hfn. }
    unfold full_link, relay_ready, dispatch_link, dispatch_link_with, mask_link.
    split; first by rewrite Hfn. split; first by rewrite Hfn. split; first done.
    split; first by rewrite Hfn. split; first by rewrite Hfn.
    split; first by right; rewrite Hfn. split; first done. split; first by rewrite Hfn.
    intros w x a. unfold slot_choice. case_match; last done.
    intros [= <-]. split; [by rewrite Hfn|done].
  - exists 128,144. unfold echo_link. cbn zeta. repeat split; by rewrite Hfn.
  - unfold pending_ready. rewrite Hheap Hfn; [exact Hheader|done].
  - exact Hv.
  - exact Hl.
  - exact Hsize.
  - right. rewrite Hheap. exists 3,(Allocation 1024 16 true HeapAlloc). by vm_compute; repeat split.
Qed.

Lemma raise_keeps : keeps_readers raise_table.
Proof.
  split; first done. intros a Ha. unfold raise_table. cbn [st_fntbl].
  rewrite lookup_insert_ne; last lia. rewrite lookup_insert_ne; [done|lia].
Qed.

Definition raise_leaf :=
  {| st_heap := argument_result thread_base; st_fntbl := raise_table.(st_fntbl) |}.

Lemma raise_echo :
  advances (to_rtexpr echo_expr) raise_table (of_val (val_of_loc (handle 11))) raise_leaf.
Proof.
  refine (exact_segment _ _ (echo_trial 20 raise_table) _ raise_leaf _ eq_refl).
  vm_compute. repeat split.
Qed.

Definition raise_profile : dispatch_profile raise_table :=
  {| profile_link := λ direct, reader_installation _ direct raise_keeps;
     profile_reject := raise_action 384;
     profile_failure := raise_ready raise_table _ _ _ eq_refl raise_link;
     profile_leaf := λ _, raise_leaf;
     profile_error_steps := raise_reaches raise_table _ _ _ _ eq_refl raise_path raise_history;
     profile_steps := raise_echo;
     profile_reserve := λ _ k, argument_reserve _ raise_table k thread_prior eq_refl |}.
