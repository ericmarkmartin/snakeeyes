From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import StackRuns StackObservation NestedCalls NestedFrames CallbackFrames.
From SnakeEyes.CAPI Require Import NativeFields.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance DispatchInstance DispatchProfile DispatchChain
  PendingFields IndicatorInstance IndicatorAgreement.

Local Open Scope nat_scope.

(* Neither the exception class address nor a bare non-null pointer
   suffices. The caller sees the very exception it received. *)
Definition indicator_bytes (fails : bool) h :=
  if fails then
    field_bytes h (indicator_cell dispatch_sites) (val_of_loc (handle 7)) ∧
    field_bytes h (type_cell (handle 7)) (val_of_loc (handle 0))
  else field_bytes h (indicator_cell dispatch_sites) (val_of_loc NULL_loc).

Section Readback.
  Variable start : state.
  Variable installed : dispatch_profile start.
  Hypothesis Hread : reader_present start.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (profile_program start installed depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation low := (stack_terminates target top (((tt,log),start),None)).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem reader_readback r u :
    low r u ->
    r = nested_result fails ∧ u.1 = (tt,log) ∧
      indicator_bytes fails u.2.(st_heap) ∧ observe r (u,pending r).
  Proof.
    intros Hrun.
    have Hsafe := profile_observed _ installed depth fails direct log.
    destruct (stack_observe _ _ _ _ _ _ Hsafe Hrun) as [Hchecked Hobs].
    destruct (observable _ _ _ _ _ _ _ _ Hobs) as (Hr & _ & Hlog). apply source_exact in Hr as ->.
    destruct (checked_reader _ _ _ Hread Hchecked) as [_ [Hcell Htype]].
    split; first done. split; first done. split; last done.
    destruct fails.
    - split; [exact (proj2 (proj2 Hcell))|exact (proj2 (proj2 (proj2 Htype)))].
    - exact (proj2 (proj2 Hcell)).
  Qed.

  Theorem reader_witness :
    fits_profile start depth fails ->
    ∃ τ, low (nested_result fails) ((tt,log),τ) ∧ indicator_bytes fails τ.(st_heap).
  Proof.
    intros Hbound. destruct (proj1 (profile_agreement _ installed depth fails direct
      log Hbound _) (proj2 (source_exact depth fails _) eq_refl)) as (τ & Hrun).
    exists τ. split; first done.
    exact (proj1 (proj2 (proj2 (reader_readback _ _ Hrun)))).
  Qed.
End Readback.

Section Witness.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (indicator_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation low := (stack_terminates target top (((tt,log),indicator_table),None)).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem indicator_readback r u :
    low r u ->
    r = nested_result fails ∧ u.1 = (tt,log) ∧
      indicator_bytes fails u.2.(st_heap) ∧ observe r (u,pending r).
  Proof. by apply reader_readback. Qed.

  Theorem indicator_witness :
    fits_indicator depth fails ->
    ∃ τ, low (nested_result fails) ((tt,log),τ) ∧ indicator_bytes fails τ.(st_heap).
  Proof. intros H. apply reader_witness; [done|by apply indicator_fits]. Qed.
End Witness.

Example direct_indicator (fails : bool) :
  ∃ τ, stack_terminates (indicator_program 1000 fails (λ _ _,true))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),indicator_table),None)
    (nested_result fails) ((tt,[]),τ) ∧ indicator_bytes fails τ.(st_heap).
Proof. apply indicator_witness. by destruct fails; vm_compute. Qed.

Example alternating_indicator (fails : bool) r :
  stack_terminates (framed_program 1000 fails PythonCallbacks.all)
    (Dispatching 13 [10;thunk_id 1000] []) (tt,None) r tt <->
  ∃ τ, stack_terminates (indicator_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),indicator_table),None) r ((tt,[]),τ).
Proof. apply indicator_exits. by destruct fails; vm_compute. Qed.
