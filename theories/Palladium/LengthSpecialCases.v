From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral Boxing GlobalLookup.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionLower ExpressionRuns ExpressionLength ExpressionRebinding
  LengthSpecialize.

(* Check the actual global first, then the builtin if absent. A later
   callback can invalidate this snapshot for another call site. *)
Definition inspect_length w : length_snapshot identity :=
  LengthSnapshot (λ name, match name with
    | LenName => match global_len w with Some x => Some x | None => builtin_len w end
    | _ => None end)
    (λ f, match f with Original => true | _ => false end).

Lemma inspect_sound w : length_evidence api integers (inspect_length w) w.
Proof.
  intros name f Hget Hbuiltin. destruct name; try done. destruct f; try done.
  split; last apply original_is_builtin.
  change (effect_at (resolve_len LenName) w (Returned Original) w).
  cbn [inspect_length observed_binding] in Hget.
  destruct (global_len w) as [f|] eqn:Hglobal.
  - injection Hget as ->. apply global_value. intros out after.
    by rewrite /read_name Hglobal.
  - apply (builtin_value _ _ _ _ _ w).
    + intros out after. by rewrite /read_name Hglobal.
    + intros out after. by rewrite /read_name Hget.
Qed.

Definition optimize_at w := specialize_length table (inspect_length w) program.

Example builtin_selected b :
  optimize_at (initial b) = explicit_length argument.
Proof. reflexivity. Qed.
Example fresh_lookup_after_argument w : optimize_at (changed w) = program.
Proof. reflexivity. Qed.
Example replacement_not_builtin : optimize_at rebound = program.
Proof. reflexivity. Qed.
Example absent_not_builtin : optimize_at absent = program.
Proof. reflexivity. Qed.

Theorem checked_results b how post :
  evaluate_return api table locals how (optimize_at (initial b)) (initial b) post <->
    post (tagged_exit ObjectValue (answer b)) (changed (initial b)).
Proof.
  rewrite /optimize_at -(specialization_source table locals _ _ api integers _ eq_refl
    (inspect_sound _)).
  - apply initial_result.
  - intros _. apply boxing_progress.
Qed.

(* The argument installs a replacement. The captured original remains
   the builtin at this call site. The next activation must re-check. *)
Lemma stale_lookup b :
  ¬ length_evidence api integers (inspect_length (initial b)) (changed (initial b)).
Proof.
  intros H. destruct (H LenName Original eq_refl eq_refl) as [Hlookup _].
  have Hr : resolve_len LenName (changed (initial b)) (Returned Replacement)
      (changed (initial b)) by apply lookup_again.
  by apply Hlookup in Hr as [Hbad _].
Qed.

(* RawLength stays scalar. The very same measurement would fail in
   MakeInteger. Only the Python object result needs that operation. *)
Definition raw_switch := Expr.Return (Expr.RawLength argument).
Definition raw_code := [ReadLocal 0; InvokeObject 0; MeasureLength].
Example keep_scalar known :
  lower_return (frame_layout table locals) (specialize_length table known raw_switch)
    = Some raw_code.
Proof. reflexivity. Qed.

Lemma raw_large_result how post :
  evaluate_return api table locals how raw_switch (initial FailBox) post <->
    post (Returned (ScalarValue 300)) (changed (initial FailBox)).
Proof.
  cbn [raw_switch argument evaluate_return evaluate evaluate_all followed].
  rewrite /followed /= !observe_success (observe_lift ObjectValue switch).
  have Hswitch : effect_at switch (initial FailBox)
      (Returned Receiver) (changed (initial FailBox)) by intros.
  rewrite (observe_at _ _ _ _ _ _ _ Hswitch) /=.
  have Hlarge : effect_at (measure Receiver) (changed (initial FailBox))
      (Returned large) (changed (initial FailBox)) by intros.
  by rewrite observe_lift (observe_at _ _ _ _ _ _ _ Hlarge).
Qed.

Example scalar_without_box :
  adequate (Λ := lang) NotStuck (Evaluating [] raw_code) (initial FailBox,None)
    (λ r σ, r = Returned (ScalarValue 300) ∧ σ = (changed (initial FailBox),None)) ∧
  (∃ n, nsteps (Λ := lang) n ([Evaluating [] raw_code],(initial FailBox,None)) []
    ([Complete (Returned (ScalarValue 300))],(changed (initial FailBox),None))).
Proof.
  have Hlower : lower_return (frame_layout table locals) raw_switch = Some raw_code by done.
  split.
  - rewrite -(lower_return_safe _ _ _ _ _ Hlower). by apply raw_large_result.
  - rewrite -(lower_return_possible _ _ _ _ _ Hlower). by apply raw_large_result.
Qed.

Example boxed_large_fails :
  adequate (Λ := lang) NotStuck (Evaluating [] fast) (initial FailBox,None)
    (λ r σ, r = Raised MemoryError ∧ σ = (changed (initial FailBox),Some MemoryError)).
Proof.
  rewrite -(lower_return_safe _ _ _ _ _ lower_specialized).
  by apply (checked_results FailBox).
Qed.
