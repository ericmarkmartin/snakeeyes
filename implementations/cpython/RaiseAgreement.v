From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns NestedCalls NestedFrames CallbackFrames.
From SnakeEyes.CAPI Require Import NativeMachine NativeCompletion NativeClosed.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns DispatchInstance DispatchProfile
  DispatchRealization IndicatorInstance IndicatorAgreement IndicatorWitness VectorServices
  RaiseCompletion RaiseResolution RaisePath RaiseInstance.

Local Open Scope nat_scope.

Definition raising_program := profile_program raise_table raise_profile.

Lemma raising_fits depth fails :
  fits_indicator depth fails -> fits_profile raise_table depth fails.
Proof.
  apply fits_any_profile.
Qed.

(* Even without an invariant on the C heap, any response on this
   route requires a complete execution of the setter on that heap. *)
Section Entry.
  Context {Frame Native A B : Type}.
  Local Notation W := (unit * list nat)%type.
  Variable choose : nat -> list nat -> W * state -> destination Frame Native.
  Variable python : participant (W * state) nat nat Frame A B.
  Variable launch : Native -> nat -> list nat -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option nat -> service nat -> W -> Prop.
  Theorem entry_executes (call : runtime_expr) f xs w σ r u τ :
    enter (stack_semantics (mixed choose python
      (native_with_resolver handles launch imports (raise_by call)))) OtherEntry f xs (w,σ) r (u,τ) <->
    r = Raised 7 ∧ u = w ∧
    ∃ v, native_path call σ v τ.
  Proof.
    rewrite (resolution_run choose python handles launch imports (raise_by call)).
    split.
    - intros (code & ρ & Hplan & Hrun). unfold raise_by in Hplan.
      destruct Hplan as [[= -> ->] [= -> ->]]. by split; last split.
    - intros (-> & -> & Hrun).
      exists (Some call),σ. done.
  Qed.

  Local Notation native := (native_with_resolver handles launch imports (raise_action 384)).
  Local Notation m := (stack_semantics (mixed choose python native)).

  Theorem raise_entry f xs w σ r u τ :
    enter m OtherEntry f xs (w,σ) r (u,τ) <->
    r = Raised 7 ∧ u = w ∧
    ∃ v, native_path (setter_call 384 (dispatch_thread dispatch_sites) (handle 7)) σ v τ.
  Proof. apply entry_executes. Qed.
End Entry.

Section Mixed.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (raising_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),raise_table),None).
  Local Notation low := (stack_terminates target top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem raising_transfer use_python P :
    adequate (Λ:=stack_language (framed_program depth fails use_python)) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s ∧ reader_result raise_table r s.1.2).
  Proof. by apply reader_transfer. Qed.

  Theorem raising_readback r u :
    low r u ->
    r = nested_result fails ∧ u.1 = (tt,log) ∧
      indicator_bytes fails u.2.(st_heap) ∧ observe r (u,pending r).
  Proof. by apply reader_readback. Qed.

  Theorem raising_witness :
    fits_indicator depth fails ->
    ∃ τ, low (nested_result fails) ((tt,log),τ) ∧ indicator_bytes fails τ.(st_heap).
  Proof. intros H. apply reader_witness; [done|by apply raising_fits]. Qed.

  Theorem raising_exits use_python :
    fits_indicator depth fails ->
    ∀ r, stack_terminates (framed_program depth fails use_python) top (tt,None) r tt <->
      ∃ τ, low r ((tt,log),τ).
  Proof. intros H. exact (profile_exits _ raise_profile depth fails direct log use_python
    (raising_fits _ _ H)). Qed.

  Theorem install_setter :
    fits_indicator depth fails ->
    ∀ r, (∃ τ, stack_terminates (indicator_program depth fails direct) top
      (((tt,log),indicator_table),None) r ((tt,log),τ)) <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros H r.
    exact (iff_trans (iff_sym (indicator_exits depth fails direct log PythonCallbacks.all H r))
      (raising_exits PythonCallbacks.all H r)).
  Qed.
End Mixed.

Example raise_alternating (fails : bool) :
  ∃ τ, stack_terminates (raising_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),raise_table),None)
    (nested_result fails) ((tt,[]),τ) ∧ indicator_bytes fails τ.(st_heap).
Proof. apply raising_witness. by destruct fails; vm_compute. Qed.
