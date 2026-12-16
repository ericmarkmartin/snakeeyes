From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionMachine
  ExpressionExact ExpressionSafety FrameExact SavedGlobalModel BoxedModel BoxedHeap BoxedSupport
  BoxedScalar SortExamples SortOperations SortSafety.

Local Definition resources : gFunctors :=
  #[invΣ;objectsΣ nat;ghost_varΣ (machine_state binding_state nat)].

Definition raw_reply mode x w :=
  tagged_exit (λ n, ScalarValue (Id:=nat) (length_Z n)) (measure_result mode x w).

(* The same operand that cannot be passed directly to an object call
   is safe as a standalone return for any two live locals, even when
   the constructor service is empty. *)
Theorem analyzed_scalar mode wrap f x w :
  live (integer_heap w) f -> live (integer_heap w) x ->
  adequate (Λ:=expression_machine (scalar_api mode wrap) use_table (use_locals f x).*2)
    NotStuck (Evaluating [] [ReadLocal 1;MeasureLength]) (w,None)
    (expression_exit use_table integer_heap
      (λ out after, out = raw_reply mode x w ∧ after = w) (use_locals f x).*2).
Proof.
  intros Hf Hx. eapply (analyzed_graph_safe _ _ _ _ resources integer_extra integer_reserve).
  - apply standalone_scalar.
  - apply integer_closed.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first done. by constructor.
  - by iIntros (γ) "H _ Hreserve"; iFrame.
  - intros γ. eapply services_local with (v := ObjectValue x); first done.
    eapply services_length; [exact (length_scalar γ false mode)|done].
  - intros out after _ Hrun.
    have Hraw : expression_at (scalar_api mode wrap) use_table (use_locals f x)
      raw_operand w (raw_reply mode x w) w.
    { eapply exact_measure with (x := x); [apply exact_local; done|by intros]. }
    by rewrite (exact_return _ _ _ _ _ _ _ _ _ Hraw) in Hrun; destruct Hrun as [<- [= <-]].
Qed.

Example analyzed_scalar_alias :
  adequate (Λ:=expression_machine (scalar_api OutOfMemory (λ _, impossible_effect))
    use_table (use_locals 2 2).*2) NotStuck
    (Evaluating [] [ReadLocal 1;MeasureLength]) (EchoInstalled,None)
    (expression_exit use_table integer_heap
      (λ out after, out = Returned (ScalarValue 300) ∧ after = EchoInstalled)
      (use_locals 2 2).*2).
Proof.
  apply (analyzed_scalar OutOfMemory (λ _, impossible_effect) 2 2 EchoInstalled);
    by exists global_receiver.
Qed.
