From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import StackRuns NestedCalls NestedFrames CallbackFrames.
From SnakeEyes.CAPI Require Import NativeFields.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance DispatchInstance DispatchProfile
  PendingFields IndicatorInstance IndicatorAgreement.

Local Open Scope nat_scope.

(* Neither the exception class address nor a bare non-null pointer
   suffices. The caller sees the very exception it received. *)
Definition indicator_bytes (fails : bool) h :=
  if fails then
    field_bytes h (indicator_cell dispatch_sites) (val_of_loc (handle 7)) ∧
    field_bytes h (type_cell (handle 7)) (val_of_loc (handle 0))
  else field_bytes h (indicator_cell dispatch_sites) (val_of_loc NULL_loc).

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
  Proof.
    intros Hrun. destruct (indicator_projection depth fails direct log _ _ Hrun)
      as (-> & Hlog & [_ [Hcell Htype]] & Hobs).
    split; first done. split; first done. split; last done.
    destruct fails.
    - split; [exact (proj2 (proj2 Hcell))|exact (proj2 (proj2 (proj2 Htype)))].
    - exact (proj2 (proj2 Hcell)).
  Qed.

  Theorem indicator_witness :
    fits_indicator depth fails ->
    ∃ τ, low (nested_result fails) ((tt,log),τ) ∧ indicator_bytes fails τ.(st_heap).
  Proof.
    intros Hbound. destruct (proj1 (profile_agreement _ indicator_profile depth fails direct
      log (indicator_fits _ _ Hbound) _) (proj2 (source_exact depth fails _) eq_refl))
      as (τ & Hrun).
    exists τ. split; first done.
    exact (proj1 (proj2 (proj2 (indicator_readback _ _ Hrun)))).
  Qed.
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
