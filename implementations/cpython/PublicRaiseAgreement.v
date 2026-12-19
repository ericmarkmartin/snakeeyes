From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns NestedCalls NestedFrames CallbackFrames.
From SnakeEyes.CAPI Require Import NativeMachine NativeCompletion NativeClosed.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns DispatchInstance DispatchProfile
  DispatchRealization IndicatorInstance IndicatorAgreement IndicatorWitness VectorServices
  RaisePath RaiseAgreement PublicRaisePath PublicRaiseInstance.

Local Open Scope nat_scope.

Definition public_program := profile_program public_table public_profile.

Section Mixed.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (public_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),public_table),None).
  Local Notation low := (stack_terminates target top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem public_transfer use_python P :
    adequate (Λ:=stack_language (framed_program depth fails use_python)) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s ∧ reader_result public_table r s.1.2).
  Proof. by apply reader_transfer. Qed.

  Theorem public_readback r u :
    low r u ->
    r = nested_result fails ∧ u.1 = (tt,log) ∧
      indicator_bytes fails u.2.(st_heap) ∧ observe r (u,pending r).
  Proof. by apply reader_readback. Qed.

  Theorem public_witness :
    fits_indicator depth fails ->
    ∃ τ, low (nested_result fails) ((tt,log),τ) ∧ indicator_bytes fails τ.(st_heap).
  Proof. intros H. apply reader_witness; [done|by apply fits_any_profile]. Qed.

  Theorem public_exits use_python :
    fits_indicator depth fails ->
    ∀ r, stack_terminates (framed_program depth fails use_python) top (tt,None) r tt <->
      ∃ τ, low r ((tt,log),τ).
  Proof. intros H. exact (profile_exits _ public_profile depth fails direct log use_python
    (fits_any_profile _ _ _ H)). Qed.

  (* Replacing the direct internal call by the generated public
     wrapper and its TLS load preserves both reachable outcomes. *)
  Theorem install_public_setter :
    fits_indicator depth fails ->
    ∀ r, (∃ τ, stack_terminates (raising_program depth fails direct) top
      (((tt,log),raise_table),None) r ((tt,log),τ)) <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros H r.
    exact (iff_trans (iff_sym (raising_exits depth fails direct log PythonCallbacks.all H r))
      (public_exits PythonCallbacks.all H r)).
  Qed.
End Mixed.

Example public_alternating (fails : bool) :
  ∃ τ, stack_terminates (public_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),public_table),None)
    (nested_result fails) ((tt,[]),τ) ∧ indicator_bytes fails τ.(st_heap).
Proof. apply public_witness. by destruct fails; vm_compute. Qed.
