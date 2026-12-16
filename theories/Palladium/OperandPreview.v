From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine ServiceUse
  StoredForward StoredScan StoredEffects StoredPrediction GetterHeap GetterProgram
  GetterOutcome OperandProgram OperandOutcome.

Local Open Scope nat_scope.
Import Forwarding.

(* A compact description of only the operations used by sample.
   The profile handles either a direct field read or its verified
   implementation by a request to service 3. *)
Definition forecast_read w : answer (nat * access_state) :=
  match w with
  | Installed true => Impossible
  | Installed false => Known (14,Replaced)
  | Replaced => Known (13,Replaced)
  end.
Definition forecast_service w (req : service_use nat) :=
  match req with
  | AttributeRead x k =>
      if bool_decide ((x,k) = (2,6)) then Preview.object_result (forecast_read w)
      else Unknown
  | _ => Unknown
  end.
Definition forecast_call w (f : nat) (xs : list nat) :=
  match xs with
  | [x] =>
      if bool_decide (f = 8) then Known (x,w)
      else if bool_decide (f = 11) then Impossible else Unknown
  | [x;y] =>
      if bool_decide (f = 22) then Known (picked w x y,w)
      else if bool_decide ((f,x,y) = (3,2,6)) then forecast_read w else Unknown
  | _ => Unknown
  end.
Definition sample_profile := Preview.Profile forecast_service forecast_call.

Lemma forecast_reader w v t :
  operand_calls 3 [2;6] w (Returned v) t -> predicts eq (forecast_read w) v t.
Proof.
  intros H. apply (operand_field w) in H as [Hr ->].
  by destruct w as [[|]|]; cbn in *; naive_solver.
Qed.

Lemma forecast_services : Preview.services_valid sample_profile operand_source_api eq.
Proof.
  intros q [name|x k|x|n] w v t -> H; try done.
  change (lift_value ObjectValue (operand_lookup x k) w (Returned v) t) in H.
  apply lifted_object_returned in H as (y & H & ->).
  cbn [sample_profile Preview.inspect forecast_service].
  case_bool_decide as Heq; last done. injection Heq as -> ->.
  apply operand_service_run in H. apply forecast_reader in H.
  by destruct w as [[|]|]; cbn in *; naive_solver.
Qed.

Lemma forecast_calls : Preview.calls_valid sample_profile operand_source_api eq.
Proof.
  intros q f xs w v t -> H. change (operand_calls f xs w (Returned v) t) in H.
  cbn [Preview.invoke sample_profile]. destruct xs as [|x [|y [|z zs]]]; try done;
    cbn [forecast_call].
  - case_bool_decide as Hecho.
    + subst f. by apply (operand_echo x w) in H as [[= ->] ->].
    + case_bool_decide as Hfail; last done. subst f.
      by apply (operand_reject x w) in H as [[=] _].
  - case_bool_decide as Hpick.
    + subst f. by apply (operand_choose x y w) in H as [[= ->] ->].
    + case_bool_decide as Heq; last done. injection Heq as -> -> ->.
      by apply forecast_reader.
Qed.

Definition sample_pool := Pools [3] read_names.
Definition sample_field := [ReadLocal 1;LoadNameLiteral 0;LookupAttribute].
Definition sample_surface := [ReadLocal 0] ++ sample_field ++ [ReadLocal 2] ++ sample_field ++
  [InvokeObject 1;InvokeObject 2].
Definition sample_prediction w (abort : bool) :=
  if abort then Impossible else Preview.object_result (forecast_read w).

Theorem forecast_sample w abort :
  let run := Predict.trace sample_profile sample_pool (body_inputs (sample_args abort)) w in
  run sample_surface [] = sample_prediction w abort ∧
  run sample_ops [] = sample_prediction w abort.
Proof. by destruct w as [[|]|], abort; vm_compute. Qed.

(* Freezing pick to the body observed on entry would mistake the
   second argument for the owner of the final result. *)
Definition stale_profile := Preview.Profile forecast_service
  (λ w f xs, match xs with
   | [x;y] => if bool_decide (f = 22) then Known (y,w) else forecast_call w f xs
   | _ => forecast_call w f xs
   end).

Theorem stale_profile_rejected :
  ¬ Preview.calls_valid stale_profile operand_source_api eq.
Proof.
  intros H. have Hrun : operand_calls 22 [14;13] Replaced (Returned 14) Replaced.
  { by apply operand_choose. }
  specialize (H _ _ _ _ _ _ eq_refl Hrun). vm_compute in H. naive_solver.
Qed.
