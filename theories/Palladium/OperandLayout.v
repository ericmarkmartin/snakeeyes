From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine
  ExpressionEval Block Flow FlowCompiler StatementSlots StatementAssign Statements
  StatementRaise NestedCatch CatchDecision StoredBlock StoredRelease StoredExecution
  StoredForward StoredSelect StoredPlan StoredPrediction GetterHeap GetterProgram
  OperandProgram OperandOutcome OperandPreview.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* left = pick(obj.field, use(obj.field))
   right = pick(obj.field, use(obj.field))
   return obj

   Neither local is read. Its lifetime still matters. *)
Definition twice_names := ["pick";"obj";"use"].
Definition twice := Block [("left",outer_call);("right",outer_call)]
  (Body 26 twice_names sample_pool (Expr.Return (Expr.Local "obj"))).
Definition discard_both := ["left";"right"].
Definition twice_slots : Suite.code :=
  Suite.Evaluate sample_surface LocalStore.Discard
    (Suite.Evaluate sample_surface LocalStore.Discard (Suite.Leaf (Stmt.Finish [ReadLocal 1]))).
Definition twice_probe := Predict.probe sample_profile sample_pool.
Definition twice_api (_ : handler_stack nat) := operand_source_api.
Definition with_pins pins abort w :=
  choose_storage twice discard_both twice_probe pins (sample_args abort) w.

(* Failure in either getter or use stops before the first store.
   After an ordinary first result, both rows of the second call
   now select the instance attribute. *)
Definition twice_needs (abort : bool) w :=
  if abort then [] else
    match w with
    | Installed true => []
    | Installed false => [14;13]
    | Replaced => [13]
    end.

Theorem twice_requirements abort w :
  candidate_layout twice discard_both twice_probe w (sample_args abort) =
    Some (twice_slots,twice_needs abort w).
Proof. by destruct w as [[|]|],abort; vm_compute. Qed.

Theorem twice_minimum abort w :
  with_pins (twice_needs abort w) abort w = Some (StoreSlots twice_slots) ∧
  ∀ pins, with_pins pins abort w = Some (StoreSlots twice_slots) ->
    covered_by pins (twice_needs abort w).
Proof. exact (candidate_minimal _ _ _ _ _ _ _ (twice_requirements abort w)). Qed.

Example stale_trial :
  choose_storage twice discard_both (Predict.probe stale_profile sample_pool)
    [13] (sample_args false) (Installed false) = Some (StoreSlots twice_slots).
Proof. by vm_compute. Qed.

Example lifetime_fallback :
  ∃ keep, with_pins [13] false (Installed false) = Some (KeepLexical keep).
Proof. vm_compute. by eexists. Qed.

Example missing_facts abort :
  ∃ keep, select_storage twice discard_both ∅ [14;13] (sample_args abort) =
    Some (KeepLexical keep).
Proof. by destruct abort; vm_compute; eexists. Qed.

Section Check.
  Context {Slot : Type}.
  Variable model : handler_stack nat -> context_model access_state nat Slot nat.
  Variable policy : handler_stack nat -> catch_policy access_state nat.
  Variable s : handler_stack nat.

  Theorem twice_scanned pins abort w :
    with_pins pins abort w = Some (StoreSlots twice_slots) ->
    block_pins twice_api model inactive_unavailable policy s twice discard_both pins
      (sample_args abort) w.
  Proof.
    intros Hpick. have Hvalid : sound_prediction twice twice_probe twice_api s eq.
    { exact (Predict.prediction_checked sample_profile twice_api s eq twice
        forecast_services forecast_calls). }
    exact (proj2 (chosen_slots _ _ _ _ _ _ _ model inactive_unavailable policy s
      eq _ _ Hvalid eq_refl Hpick)).
  Qed.

  Theorem twice_equivalent pins abort w plan mode post release :
    with_pins pins abort w = Some plan -> silent_for pins release ->
    (evaluate_block operand_source_api mode twice (sample_args abort) w post <->
      plan_observation twice discard_both (sample_args abort) twice_api s release no_bits
        plan mode w post).
  Proof.
    intros Hpick Hquiet.
    eapply (choice_sound twice discard_both twice_probe pins (sample_args abort) w
      twice_api model inactive_unavailable policy s eq release no_bits); first done.
    destruct plan; first done. split; last done.
    exact (Predict.prediction_checked sample_profile twice_api s eq twice
      forecast_services forecast_calls).
  Qed.
End Check.
