From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy EchoPath NestedInstance WrappedInstance
  ExceptionCode NoArgsSteps VectorServices MaskService ReplyService ThreadSupply
  OccurrenceLabels OccurrenceService CheckCallFrame PendingFields
  DispatchHeap DispatchBinding DispatchLink DispatchRelayWP DispatchInstance DispatchProfile
  ThreadInstance ThreadStorage ThreadRejection.

Local Open Scope Z_scope.

(* Both indicator functions are ordinary entries. They receive their
   arguments through C stack slots, including on nested callbacks. *)
Definition indicator_table :=
  {| st_heap := full_heap;
     st_fntbl := <[272 := occurrence_body 368]>
       (<[368 := impl_Py_TYPE]> thread_table.(st_fntbl)) |}.

Lemma indicator_code_link : occurrence_link dispatch_sites indicator_table.(st_fntbl).
Proof. right. exists 368. by split. Qed.

Lemma indicator_check_link : reply_link dispatch_sites indicator_table.
Proof. right. exists checker_symbols. split; first done. split; first done. apply indicator_code_link. Qed.

Lemma indicator_tls : thread_link sites_here indicator_table.
Proof.
  right. exists tls_here,0%nat. split; first done. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
  - exact tls_kept.
Qed.

Lemma indicator_installation direct :
  dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
    indicator_table 1 nested_tail.
Proof.
  destruct (thread_installation direct) as [_ _ _ Hv Hl Hsize _].
  constructor.
  - have Hget : thread_link (public_sites dispatch_sites) indicator_table by apply indicator_tls.
    have Hcheck := indicator_check_link.
    unfold full_link, relay_ready, dispatch_link, dispatch_link_with. repeat split; try done; try reflexivity.
    all: try by right.
    all: unfold slot_choice in *; repeat case_match; simplify_eq; done.
  - exists 128,144. repeat split.
  - exists thread_base,HeapAlloc. split; first apply thread_prior.
    split; [right; exact thread_clear|apply argument_allocation, thread_prior].
  - exact Hv.
  - exact Hl.
  - exact Hsize.
  - right. exists 3,(Allocation 1024 16 true HeapAlloc). by vm_compute; repeat split.
Qed.

Definition indicator_end :=
  {| st_heap := argument_result thread_base; st_fntbl := indicator_table.(st_fntbl) |}.

Lemma indicator_leaf :
  advances (to_rtexpr echo_expr) indicator_table (of_val (val_of_loc (handle 11))) indicator_end.
Proof.
  refine (exact_segment _ _ (echo_trial 20 indicator_table) _ indicator_end _ eq_refl).
  vm_compute. repeat split.
Qed.

Definition indicator_profile : dispatch_profile indicator_table :=
  {| profile_link := indicator_installation;
     profile_reject := thread_reject;
     profile_failure := reject_updates_thread indicator_table eq_refl;
     profile_leaf := λ _, indicator_end;
     profile_error_steps := thread_reject_run indicator_table _ eq_refl;
     profile_steps := indicator_leaf;
     profile_reserve := λ _ k, argument_reserve _ indicator_table k thread_prior eq_refl |}.
