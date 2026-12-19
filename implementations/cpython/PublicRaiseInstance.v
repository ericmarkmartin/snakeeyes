From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeReserve.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoPath NestedInstance VectorServices DispatchHeap
  DispatchBinding DispatchInstance DispatchProfile ThreadInstance ThreadStorage
  RaiseCompletion RaiseResolution RaiseInstance PublicRaise PublicRaisePath.

Local Open Scope Z_scope.

Lemma public_keeps : keeps_readers public_table.
Proof.
  split; first done. intros a Ha. unfold public_table. cbn [st_fntbl].
  rewrite lookup_insert_ne; last lia. exact (proj2 raise_keeps _ Ha).
Qed.

Definition public_action := raise_by (public_setter 432 (handle 7)).

Lemma public_ready :
  rejection_rule handles dispatch_sites public_table 1 nested_tail public_action.
Proof.
  apply write_ready; first done. intros σ Htable.
  apply (public_writes _ 160 384 400 416 tls_here).
  - apply val_to_of_loc.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
  - exists 2,(Allocation 832 8 true GlobalAlloc). by vm_compute; repeat split.
  - exact tls_root.
  - unfold public_link, setter_link. rewrite Htable. exact public_linked.
Qed.

(* Echo retires five pointers and two integers. The sixth block
   on the error branch is instead a pointer. Reserve exactly the
   history of the branch that will be executed. *)
Definition public_leaf (fails : bool) :=
  if fails then public_end else
    {| st_heap := argument_result thread_base; st_fntbl := public_table.(st_fntbl) |}.

Lemma public_echo :
  advances (to_rtexpr echo_expr) public_table (of_val (val_of_loc (handle 11)))
    (public_leaf false).
Proof.
  refine (exact_segment _ _ (echo_trial 20 public_table) _ (public_leaf false) _ eq_refl).
  vm_compute. repeat split.
Qed.

Lemma public_reserve fails (k : nat) :
  8192 + 16 * k ≤ max_alloc_end ->
  reserve public_table (public_leaf fails).(st_heap) public_table k.
Proof.
  intros Hroom. apply (start_reserve _ _ 8192).
  - destruct fails; first exact public_limit. exact (argument_limit _ thread_prior).
  - exact (argument_space _ public_table k thread_prior eq_refl Hroom).
Qed.

Definition public_profile : dispatch_profile public_table :=
  {| profile_link := λ direct, reader_installation _ direct public_keeps;
     profile_reject := public_action;
     profile_failure := public_ready;
     profile_leaf := public_leaf;
     profile_error_steps := write_reaches public_table public_end.(st_heap) _ _ _ eq_refl public_path
       (reflexivity public_end.(st_heap).(hs_allocs));
     profile_steps := public_echo;
     profile_reserve := public_reserve |}.
