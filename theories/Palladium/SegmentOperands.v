From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionOwnership ExpressionBoundary SortServices SegmentEffect RootCoverage.

(* A load sequence is silent and total, and pushes its results in
   evaluation order. The actual stack stores them in reverse order. *)
Section Loads.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation run := (stack_eval api table inputs Possible).
  Local Notation op_effect := (perform api table inputs).

  Inductive loads : list instruction -> list (datum Id) -> Prop :=
  | LoadsNone : loads [] []
  | LoadsNext op code v vs :
      needs_service AtomicCalls op = false ->
      arity op = 0 ->
      op_effect op [] = succeed v ->
      loads code vs ->
      loads (op::code) (v::vs).

  Lemma loads_run code vs stack tail w k fail :
    loads code vs ->
    (run (code ++ tail) stack w k fail <-> run tail (rev vs ++ stack) w k fail).
  Proof.
    induction 1 as [|op code v vs _ Ha Hstep _ IH] in stack |- *; first done.
    have Ho : instruction_effect api table inputs op stack = succeed v.
    { pose proof (proj1 (instruction_inputs api table inputs op [] stack Ha)) as Hop.
      by rewrite Hstep in Hop. }
    cbn [app stack_eval rev]. unfold followed. rewrite Ho observe_success Ha.
    rewrite -app_assoc. apply IH.
  Qed.

  (* The service for a single final operation suffices. Any successful
     segment result comes from that operation in the input world. *)
  Lemma loads_segment code vs op w v t :
    loads code vs -> arity op = length vs ->
    segment_effect api table inputs (code ++ [op]) w (Returned v) t ->
    op_effect op vs w (Returned v) t.
  Proof.
    intros Hload Harity Hstep.
    have Hrun : stack_return api table inputs Possible (code ++ [op]) [] w
        (λ out u, out = Returned v ∧ u = t).
    { apply segment_possible. by exists (Returned v), t. }
    rewrite /stack_return (loads_run _ _ _ _ _ _ _ Hload)
      (stack_arguments _ _ _ _ _ _ _ _ _ _ _ Harity) in Hrun.
    destruct Hrun as ([y|e] & after & H & Hpost).
    - by destruct Hpost as [[= ->] ->].
    - by destruct Hpost as [[=] _].
  Qed.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable policy : call_policy.
  Local Notation svc := (services api table inputs γ heap (private_roots extra) policy).
  Local Notation support := (supports_expression γ heap (private_roots extra)).

  Lemma loads_services code vs stack tail w :
    loads code vs -> svc (rev vs ++ stack) tail w -> svc stack (code ++ tail) w.
  Proof.
    induction 1 as [|op code v vs Hsvc Ha Hstep _ IH] in stack |- *; first done.
    cbn [rev app]. rewrite -app_assoc. intros Htail. split.
    - by destruct op,policy.
    - intros y t. pose proof (proj1 (instruction_inputs api table inputs op [] stack Ha)) as Hop.
      cbn [rev app] in Hop. rewrite Hop Ha.
      change (op_effect op [] w (Returned y) t -> svc (y::stack) (code ++ tail) t).
      rewrite Hstep. intros [[= <-] ->]. by apply IH.
  Qed.

  Theorem operand_services code vs op w :
    loads code vs -> arity op = length vs ->
    (needs_service policy op = true ->
      ⊢ support (input_roots table inputs) w (op_effect op vs)) ->
    svc [] (code ++ [op]) w.
  Proof.
    intros Hload Hlen Hsupports. apply (loads_services _ _ _ _ _ Hload). split; last done.
    intros Hneed. rewrite /owns_operation (proj1 (instruction_inputs _ _ _ _ _ _ Hlen)).
    iApply (support_covered γ heap extra (input_roots table inputs)); last iApply (Hsupports Hneed).
    intros y Hy. apply elem_of_app. by right.
  Qed.
End Loads.
