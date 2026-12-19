From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride RetainedHook CallStack.
From SnakeEyes.Palladium Require Import ExpressionEffects ExpressionHook StackWP StackRuns StackCallbacks
  StackCallbackGraph StackObservation.
From SnakeEyes.CAPI Require Import NativeFraming.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedPrograms MixedRefinement MixedSafety.
From SnakeEyes.CPython Require Import VectorProbeInstance ProbeRelay ProbeProgram ProbeInstallation ProbeRefinement
  ProbeChecked PendingFields DeliveryTable DeliveryProgram DeliveryObservation DeliveryExecution.

Local Open Scope nat_scope.

Definition physical_exit s model log r u :=
  ∃ τ, stack_terminates (delivery_program s model) (Dispatching 13 [10;11] [])
    (((hook_start,log),delivery_table s),None) r ((u,log),τ).

Section Agreement.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation high := (callback_program model).
  Local Notation low := (delivery_program s model).
  Local Notation top := (Dispatching 13 [10;11] []).
  Local Notation out := (name_exception (λ _ : unit,7) answer).
  Local Notation start := (delivery_table s).
  Local Notation initial := (((hook_start,log),start),None).
  Local Notation observe := (physical_observation s log answer final).

  Definition physical_verified :=
    adequate (Λ:=stack_language low) NotStuck top initial observe ∧
    ∃ τ, stack_terminates low top initial out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ extends_heap (reply_image s out) τ.(st_heap) ∧
      pending_fields probe_pointers probe_sites (pending out) τ.(st_heap).

  Hypothesis Hreader : reader_update (Σ:=mixed_Σ) model answer final.
  Hypothesis Hcase : reader_case out.

  Theorem physical_agrees : physical_verified.
  Proof.
    split; first exact (physical_reader_safe s model log answer final Hcase Hreader).
    destruct (physical_reader_completes s model log answer final Hcase (proj1 Hreader))
      as (τ & Hrun & Hft & Hkeep).
    exists τ. split; first exact Hrun. split; first exact Hft.
    split; first exact Hkeep. exact (reply_pending s out _ Hcase Hkeep).
  Qed.

  (* Client postconditions see the same Python frame world. The
     additional conjunct describes the installed physical exception
     indicator even after the last suspended C frame has returned. *)
  Theorem transfer_physical_reader P :
    adequate (Λ:=stack_language high) NotStuck top (hook_start,None) P ->
    adequate (Λ:=stack_language low) NotStuck top initial
      (λ r u, P r (u.1.1.1,u.2) ∧ observe r u).
  Proof.
    intros Hclient.
    destruct (physical_reader_safe s model log answer final Hcase Hreader) as [Hpost Hsafe].
    constructor; last done. intros threads u r Hrun.
    have H := Hpost threads u r Hrun. split; last done.
    destruct H as (Hr & Herr & Hworld & _). rewrite Herr.
    apply (stack_observe _ _ _ _ _ _ Hclient).
    apply (stack_relay_trace _ _ _ (proj1 Hreader)). by rewrite Hworld.
  Qed.

  (* No filter on the final heap is needed to exclude bad outcomes. *)
  Theorem physical_reader_exits r u :
    stack_terminates high top (hook_start,None) r u <-> physical_exit s model log r u.
  Proof.
    rewrite (stack_relay_trace _ _ _ (proj1 Hreader)).
    destruct physical_agrees as [Hsafe (τ & Hrun & _)].
    split; first by intros [-> ->]; exists τ.
    intros (last & Hcomplete).
    destruct (stack_observe _ _ _ _ _ _ Hsafe Hcomplete) as (Hr & _ & Hu & _).
    split; first done. by injection Hu.
  Qed.

  Theorem install_delivery r u :
    reader_exit s model log (probe_start s) r u <-> physical_exit s model log r u.
  Proof.
    rewrite -physical_reader_exits. symmetry. exact (probe_exits s model log answer final Hreader r u).
  Qed.
End Agreement.

Theorem physical_returns_name s log :
  physical_verified s (retained_lookup plain_hooks) log (Returned 6) retained_success.
Proof. apply physical_agrees; [apply reader_success|by left]. Qed.

Theorem physical_propagates s log :
  physical_verified s (retained_lookup propagate_base) log (Raised tt) retained_error.
Proof. apply physical_agrees; [apply reader_failure|by right]. Qed.
