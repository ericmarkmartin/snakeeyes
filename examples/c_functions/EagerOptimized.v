From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Text CallStack.
From SnakeEyes.Palladium Require Import ExpressionFrame StackWP StackRuns GetterHeap
  DoubleRead EagerProgram EagerSchedule EagerOptional.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms EagerMethods
  EagerVerification.

Local Open Scope nat_scope.
Local Notation start read x n make := (Dispatching 24 [read;x;n;make] []).

Section Optimization.
  Variable kind : Eager.failure.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (EagerC.stack kind ptr syms).
  Local Notation source := (frame_execution (Eager.bodies Reads.Both) (eager_optimized kind)).

  (* Every reached triple consults the new invocation-time guard.
     Wrong names and other callees still enter ordinary dispatch. *)
  Theorem generated_optional_exact read x n make w log σ r u :
    linked syms σ -> capacity σ 1 ->
    (source [read;x;n;make] w r u <->
      ∃ tail τ, stack_terminates p (start read x n make) (((w,log),σ),None)
        r ((u,tail),τ) ∧ preserved σ τ).
  Proof. rewrite eager_both. apply checked_eager_exact. Qed.

  (* After identification of both callees, a text key on each
     successful inner lookup suffices to use the two slot operations.
     An early exception does not require any fact about the key. *)
  Theorem generated_fields_exact x n w log σ r u :
    (∀ d t, Eager.pair kind x 6 w (Returned d) t -> is_Some (payload access_strings t n)) ->
    linked syms σ -> capacity σ 1 ->
    (eager_fields kind x n w r u <->
      ∃ tail τ, stack_terminates p (start 10 x n 10) (((w,log),σ),None)
        r ((u,tail),τ) ∧ preserved σ τ).
  Proof.
    intros Hkey. rewrite -(eager_fields_exact kind x n w r u Hkey).
    apply generated_optional_exact.
  Qed.

  Theorem optimized_safe read x n make w log σ :
    Forall (live (access_heap w)) [24;read;x;n;make] -> linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start read x n make) (((w,log),σ),None)
      (λ r s, generated_eager_post kind read x n make w log σ r s ∧
        source [read;x;n;make] w r s.1.1.1).
  Proof.
    intros Hlive Hlink.
    destruct (generated_eager_safe kind ptr syms read x n make w log σ Hlive Hlink)
      as [Hresult Hsafe]. constructor; last done.
    intros rest s out Hrun. have Hpost := Hresult rest s out Hrun.
    split; first done. rewrite eager_both. exact (proj1 (proj1 Hpost)).
  Qed.
End Optimization.
