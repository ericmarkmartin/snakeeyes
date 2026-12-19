From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result CallStack Objects.
From SnakeEyes.Palladium Require Import StackWP NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import ReferenceCounts EchoAdequacy EchoInstance EchoPath
  NoArgsSteps NestedBinding NestedAgreement NestedInstance WrappedInstance StackAgreement
  VectorCountCode VectorServices MaskService DispatchLink DispatchRelayWP DispatchBinding DispatchSafety
  DispatchHeap CheckCallFrame ReplyService DispatchRealization.

Local Open Scope Z_scope.

Definition dispatch_sites :=
  VectorSites sites_here 192 208 224 240 272 (handle 0) ltac:(discriminate).

(* Diagnostic functions and strings are never used on either
   well-formed branch. Only the indicator read is an active import. *)
Definition checker_symbols : check_symbols :=
  {| ck_system := handle 100; ck_missing_fn := handle 101; ck_missing_text := handle 102;
     ck_unexpected_fn := handle 103; ck_unexpected_text := handle 104;
     ck_drop := fn_loc 288; ck_occurred := fn_loc 272;
     ck_report_missing_fn := fn_loc 304; ck_report_missing_text := fn_loc 320;
     ck_report_unexpected_fn := fn_loc 336; ck_report_unexpected_text := fn_loc 352 |}.

Definition linked_table (checker mask : bool) :=
  let fns := <[176 := dispatch_body dispatch_sites]> wrapped_start.(st_fntbl) in
  let counted := if mask then <[208 := impl__PyVectorcall_NARGS]> fns else fns in
  {| st_heap := vector_heap checker 1;
     st_fntbl := if checker then <[240 := check_body checker_symbols]> counted else counted |}.

Definition vector_table := linked_table false.
Definition routed_start := vector_table false.
Definition masked_start := vector_table true.
Definition checked_start := linked_table true true.

Lemma nested_indicator depth w e info :
  object_at (nest_heap depth w) e info ->
  current_type dispatch_sites (Some e) = handle (class_id info) ∧
  valid_ptr (handle (class_id info)) checked_start.(st_heap).
Proof.
  intros H. have Hd : info = nest_meta ∨ info = nest_object.
  { rewrite /object_at /nest_heap lookup_insert_Some lookup_gset_to_gmap_Some in H.
    naive_solver. }
  destruct Hd as [->| ->]; split; [done|apply class_present|done|apply class_present].
Qed.

Lemma vector_temporary mask :
  mask_space dispatch_sites (vector_table mask) = (if mask then 1 else 0)%nat.
Proof. by destruct mask; vm_compute. Qed.

Lemma helper_temporary checker mask :
  helper_space dispatch_sites (linked_table checker mask) =
    (if checker then 2 else if mask then 1 else 0)%nat.
Proof. by destruct checker, mask; vm_compute. Qed.

(* Slot availability may vary between calls. Direct callbacks use
   the same imported entry and pass the callable as their first argument. *)
Definition routes := (unit * list nat -> nat -> bool)%type.
Definition slot_choice (direct : routes) : slot_policy :=
  λ w x, if direct w x then Some 256 else None.

Lemma installed_checker checker mask :
  reply_link dispatch_sites (linked_table checker mask).
Proof.
  destruct checker.
  - right. exists checker_symbols. destruct mask; repeat split; by left.
  - left. by destruct mask.
Qed.

Lemma linked_occurrence checker mask :
  (linked_table checker mask).(st_fntbl) !! occurred_at dispatch_sites = None.
Proof. by destruct checker, mask. Qed.

Lemma linked_installation checker mask direct :
  dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
    (linked_table checker mask) 1 nested_tail.
Proof.
  destruct wrapped_link as [Hrelay Hwrapper _ Ha Hv Hl Hsize]. constructor.
  - have Hcheck := installed_checker checker mask.
    unfold full_link, relay_ready, dispatch_link, dispatch_link_with. repeat split; try exact Hcheck.
    all: destruct checker, mask; try reflexivity.
    all: try by left.
    all: try by right.
    all: unfold slot_choice in *; repeat case_match; simplify_eq; done.
  - exists 128,144. destruct checker, mask; repeat split.
  - exists (class_base checker),HeapAlloc. split; first apply class_valid.
    split; [left; apply linked_occurrence|apply vector_allocation].
  - exact Hv.
  - exact Hl.
  - exact Hsize.
  - destruct checker.
    + right. exact (proj2 class_present).
    + left. by destruct mask.
Qed.

Lemma linked_leaf checker mask :
  let σ := linked_table checker mask in
  advances (to_rtexpr echo_expr) σ (of_val (val_of_loc (handle 11))) (vector_end checker σ).
Proof.
  intros σ. refine (exact_segment _ _ (echo_trial 20 σ) _ (vector_end checker σ) _ eq_refl).
  unfold σ. destruct checker, mask; vm_compute; repeat split.
Qed.

Definition vector_link := linked_installation false.
Definition vector_leaf := linked_leaf false.

Local Open Scope nat_scope.

Definition routed_program depth fails direct :=
  dispatched_program depth fails handles symbols_here dispatch_sites (slot_choice direct).

Theorem linked_safe checker mask depth fails direct log :
  adequate (Λ:=stack_language (routed_program depth fails direct)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),linked_table checker mask),None)
    (NestedAgreement.observation depth fails handles 1 nested_tail log).
Proof.
  unfold routed_program, observation. destruct fails.
  - apply dispatch_error; [apply linked_installation| |apply linked_occurrence]. split; first done. by left.
  - apply dispatch_success; first apply linked_installation. split; first done. by left.
Qed.

Definition vector_safe := linked_safe false.
Definition routed_link := vector_link false.
Definition routed_leaf := vector_leaf false.
Definition routed_safe := vector_safe false.
