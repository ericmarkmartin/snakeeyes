From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Length Boxing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionLower
  ExpressionEffects ExpressionEval ExpressionRuns ExpressionOwnership ExpressionSafety ScalarSafety
  SavedGlobalModel BoxedModel BoxedHeap BoxedProgram BoxedSupport BoxedRuns.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

(* Standalone runtime caller. Inputs are aliases and each has its own
   loan. The integer constructor is arbitrary and may even be absent. *)
Definition scalar_api mode wrap :=
  ExpressionRuntime read_target (lookup_field (boxed_api mode))
    (call_object (boxed_api mode)) 1000%Z (graph_length mode) wrap.
Definition scalar_table : pools nat := Pools [] [].
Definition alias_inputs := [ObjectValue 2;ObjectValue 2].
Definition scalar_code := [ReadLocal 1;MeasureLength].
Definition scalar_reply mode w :=
  tagged_exit (λ n, ScalarValue (Id:=nat) (length_Z n)) (measure_result mode 2 w).

Example scalar_lower :
  lower_return (Layout [0;1] 0 0) (Expr.Return (Expr.RawLength (Expr.Local 1))) =
    Some scalar_code.
Proof. reflexivity. Qed.

Theorem scalar_adequacy mode wrap w :
  adequate (Λ:=expression_machine (scalar_api mode wrap) scalar_table alias_inputs)
    NotStuck (Evaluating [] scalar_code) (w,None)
    (expression_exit scalar_table integer_heap
      (λ out after, out = scalar_reply mode w ∧ after = w) alias_inputs).
Proof.
  apply (scalar_safe _ _ _ _ _ resources integer_extra integer_reserve 1 2).
  - done.
  - apply integer_closed.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists global_receiver.
    constructor; [by exists global_receiver|constructor].
  - by iIntros (γ) "H _ Hreserve"; iFrame.
  - intros γ. exact (length_scalar γ false mode).
  - by intros r after [-> ->].
Qed.

Theorem scalar_run mode wrap w :
  ∃ k, language.nsteps (Λ:=expression_machine (scalar_api mode wrap) scalar_table alias_inputs) k
    ([Evaluating [] scalar_code],(w,None)) []
    ([Complete (scalar_reply mode w)],(w,pending (scalar_reply mode w))).
Proof.
  have Hobs := scalar_observation (scalar_api mode wrap) scalar_table alias_inputs
    1 2 Possible w (λ out σ, out = scalar_reply mode w ∧ σ = (w,pending out)) eq_refl.
  destruct (proj2 Hobs) as (k & out & σ & Hsteps & -> & ->).
  - exists (measure_result mode 2 w), w. split; first done.
    unfold scalar_reply. by destruct (measure_result mode 2 w).
  - by exists k.
Qed.

(* The very same scalar length is available without a constructor
   and on the runtime whose boxed version raises exception 19. *)
Example scalar_succeeds_before_allocation opt :
  scalar_reply OutOfMemory EchoInstalled = Returned (ScalarValue 300) ∧
  effect_at (call (boxed_calls opt OutOfMemory) 10 length_args) PickInstalled
    (Raised 19) EchoInstalled ∧
  (∀ wrap, ∃ k, language.nsteps (Λ:=expression_machine (scalar_api OutOfMemory wrap)
    scalar_table alias_inputs) k ([Evaluating [] scalar_code],(EchoInstalled,None)) []
      ([Complete (Returned (ScalarValue 300))],(EchoInstalled,None))).
Proof.
  split; first done. split; first apply boxed_effect.
  intros wrap. apply (scalar_run OutOfMemory wrap EchoInstalled).
Qed.
