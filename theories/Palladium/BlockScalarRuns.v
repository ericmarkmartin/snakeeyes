From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Length NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionExact StackProgram Block BlockControl BlockExact BlockScalar
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedProgram SortExamples.

Local Open Scope string_scope.

(* Keep the bounded witness in a specification only. At runtime
   BoxFirst saves the cached object, the other two save a scalar. *)
Definition first_length strategy mode w :=
  match measure_result mode 2 w with
  | Raised e => Raised e
  | Returned n =>
      match strategy with
      | BoxFirst => if Z.eqb (length_Z n) 7 then Returned n else Raised 19
      | _ => Returned n
      end
  end.
Definition saved_value strategy (n : length_value 1000) : datum nat :=
  match strategy with
  | BoxFirst => ObjectValue 17
  | _ => ScalarValue (length_Z n)
  end.
Definition last_length strategy mode n :=
  match strategy with
  | BoxSaved => constructed n
  | BoxFresh => length_reply mode
  | BoxFirst => Returned 17
  end.
Definition snapshot_answer strategy mode w :=
  match first_length strategy mode w with
  | Raised e => Raised e
  | Returned n =>
      match switch_answer w with
      | Raised e => Raised e
      | Returned _ => last_length strategy mode n
      end
  end.
Definition snapshot_world strategy mode w :=
  match first_length strategy mode w with
  | Raised _ => w
  | Returned _ => EchoInstalled
  end.

Definition snapshot_args := body_locals (returning raw_block) length_args.
Definition with_saved (value : datum nat) := ("saved",value) :: snapshot_args.

Section Runs.
  Variable strategy : length_strategy.
  Variable mode : length_mode.
  Local Notation api := (length_interface strategy mode).
  Local Notation m := (length_semantics strategy mode).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation bodies := (length_blocks strategy).
  Local Notation result := (tagged_exit ObjectValue).

  Lemma length_change w :
    effect_at (call m 3 [2]) w (switch_answer w) EchoInstalled.
  Proof.
    eapply (exact_block length_select (boxed_api mode) bodies native SwitchLength).
    - done.
    - by eexists; reflexivity.
    - apply bind_return. eapply exact_get with (x:=2) (name:=13).
      + by apply exact_local.
      + by eapply exact_literal.
      + apply trigger_at.
  Qed.

  Lemma save_length timing w :
    expression_at api target_table snapshot_args (first_expression timing) w
      (tagged_exit (saved_value timing) (first_length timing mode w)) w.
  Proof.
    have Hmeasure : expression_at api target_table snapshot_args raw_operand w
      (tagged_exit (λ n, ScalarValue (length_Z n)) (measure_result mode 2 w)) w.
    { eapply exact_measure with (x:=2); [by apply exact_local|by intros]. }
    unfold first_length. destruct (measure_result mode 2 w) as [n|e].
    - destruct timing; try exact Hmeasure.
      have Hbox : expression_at api target_table snapshot_args (Expr.BoxInteger raw_operand)
        w (result (constructed n)) w.
      { eapply exact_box; [exact Hmeasure|apply cached_at]. }
      unfold constructed in Hbox. destruct (Z.eqb (length_Z n) 7); exact Hbox.
    - destruct timing; try exact Hmeasure. by apply operand_error.
  Qed.

  Lemma switch_with_saved value w :
    expression_at api target_table (with_saved value) switch_call w
      (result (switch_answer w)) EchoInstalled.
  Proof.
    eapply exact_call with (f:=3) (xs:=[2]).
    - by apply exact_local.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply length_change.
  Qed.

  Lemma finish_length timing n item :
    let locals := ("item",ObjectValue item) :: with_saved (saved_value timing n) in
    expression_at api target_table locals (final_expression timing) EchoInstalled
      (result (last_length timing mode n)) EchoInstalled.
  Proof.
    intros locals. destruct timing.
    - eapply exact_box with (z:=length_Z n); [by apply exact_local|apply cached_at].
    - have Hmeasure : expression_at api target_table locals raw_operand EchoInstalled
        (tagged_exit (λ v, ScalarValue (length_Z v)) (measure_result mode 2 EchoInstalled))
        EchoInstalled.
      { eapply exact_measure with (x:=2); [by apply exact_local|by intros]. }
      destruct mode.
      + eapply exact_box with (z:=length_Z cached_value); [exact Hmeasure|apply cached_at].
      + eapply operand_error. exact Hmeasure.
      + eapply exact_box with (z:=length_Z uncached_value); [exact Hmeasure|apply cached_at].
    - by apply exact_local.
  Qed.

  Theorem length_block_effect w :
    effect_at (call m 10 length_args) w (snapshot_answer strategy mode w)
      (snapshot_world strategy mode w).
  Proof.
    eapply (exact_block length_select (boxed_api mode) bodies native Snapshot).
    - done.
    - exists (length_segments strategy). by destruct strategy.
    - have Hfirst := save_length strategy w.
      unfold snapshot_answer, snapshot_world.
      destruct (first_length strategy mode w) as [n|e]; last by eapply bind_error.
      eapply bind_exact with (v:=saved_value strategy n) (mid:=w); first exact Hfirst.
      have Hchange := switch_with_saved (saved_value strategy n) w.
      destruct (switch_answer w) as [x|err]; last by eapply bind_error.
      eapply bind_exact with (v:=ObjectValue x) (mid:=EchoInstalled); first exact Hchange.
      apply bind_return. exact (finish_length strategy n x).
  Qed.
End Runs.
