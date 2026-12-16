From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Boxing Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects Block BlockRefinement ScalarClosure
  ScalarObservation SavedGlobalModel BoxedModel BoxedProgram BlockScalar
  BlockScalarRuns BlockScalarRaw.

(* The slot table is a policy of this example runtime. On object 2
   the handler initially uses the scalar block with captured function
   3. Once the callback edits the namespace, subsequent calls select
   the primitive handler directly. The block's own measurement always
   uses the lower-level graph_length, avoiding self-dispatch. *)
Inductive measure_slot := SavedMethod | PrimitiveMethod.
Definition measure_lookup (w : binding_state) (x : nat) :=
  if Nat.eqb x 2 then
    match w with EchoInstalled => Some PrimitiveMethod | _ => Some SavedMethod end
  else None.
Definition measure_missing (_ : nat) (w : binding_state) (e : nat) (after : binding_state) :=
  e = 18 ∧ after = w.
Definition saved_closure := ScalarClosure raw_block [3].
Definition measure_handler mode slot :=
  match slot with
  | SavedMethod => scalar_method (length_interface BoxSaved mode) 1000 saved_closure
  | PrimitiveMethod => graph_length mode
  end.
Definition measure_action mode :=
  Length.length_call 1000 measure_lookup measure_missing (measure_handler mode).
Definition measure_encoded mode :=
  size_call 1000 measure_lookup measure_missing (measure_handler mode).

Lemma measure_closure_at mode w :
  effect_at (block_operation (length_interface BoxSaved mode) raw_block length_args)
    w (raw_across mode w) (raw_after mode w).
Proof.
  intros r t. unfold block_operation.
  eapply iff_trans; first exact (return_saved mode w _ (λ v u, v = r ∧ u = t)).
  naive_solver.
Qed.

Lemma measure_closure_range mode w : length_format 1000 (raw_across mode w).
Proof. destruct mode, w; cbn; auto; lia. Qed.

Lemma measure_block_observed mode w :
  effect_at (observed_scalar (measure_handler mode SavedMethod 2))
    w (raw_across mode w) (raw_after mode w).
Proof.
  apply scalar_body_observed.
  - by eexists; reflexivity.
  - apply measure_closure_range.
  - apply measure_closure_at.
Qed.

Lemma measure_at mode w :
  effect_at (observed_scalar (measure_action mode 2))
    w (raw_across mode w) (raw_after mode w).
Proof.
  destruct w.
  - eapply selected_observed with (s:=SavedMethod); [done|apply measure_block_observed].
  - eapply selected_observed with (s:=SavedMethod); [done|apply measure_block_observed].
  - eapply selected_observed with (s:=PrimitiveMethod); first done.
    have H := lift_value_at (λ n, ScalarValue (Id:=nat) (length_Z n))
      (graph_length mode 2) EchoInstalled (measure_result mode 2 EchoInstalled)
      EchoInstalled ltac:(by intros).
    destruct mode; exact H.
Qed.

Theorem measure_encoding mode w z err t :
  measure_encoded mode 2 w z err t <->
    t = raw_after mode w ∧
    match raw_across mode w with
    | Returned (ScalarValue n) => z = n ∧ err = None
    | Returned (ObjectValue _) => False
    | Raised e => z = (-1)%Z ∧ err = Some e
    end.
Proof. apply encode_observed, measure_at. Qed.

Example reselect_after_success :
  measure_encoded CacheHit 2 PickInstalled 300 None EchoInstalled ∧
  measure_encoded CacheHit 2 EchoInstalled 7 None EchoInstalled.
Proof. by rewrite !measure_encoding. Qed.

Example reselect_after_error :
  measure_encoded CacheHit 2 PickAndRaise (-1) (Some 7) EchoInstalled ∧
  measure_lookup EchoInstalled 2 = Some PrimitiveMethod.
Proof. by rewrite measure_encoding. Qed.

(* Agreement concerns completed outcomes and worlds. The larger
   shared-stack body exposes more internal steps than this composite
   runtime action. *)
Theorem measure_then_box mode w r t :
  boxed_size cached_ints (measure_action mode) 2 w r t <->
  call (length_semantics BoxSaved mode) 10 length_args w r t.
Proof.
  rewrite (box_observed _ _ _ _ _ _ _ _ (measure_at mode w))
    (length_block_effect BoxSaved mode w).
  have H7 := cached_at cached_value EchoInstalled r t.
  have H300 := cached_at uncached_value EchoInstalled r t.
  destruct w, mode; first [done|exact H7|exact H300].
Qed.
