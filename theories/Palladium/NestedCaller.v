From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionExact
  ExpressionLength ExpressionFrame FrameExact LengthSpecialize StackProgram
  Block BlockControl BlockExact SavedGlobalModel SavedGlobalProgram BoxedModel BoxedProgram
  NestedMeasure NestedCompression.

Local Open Scope string_scope.

Definition query_result w : api_result nat nat :=
  match w with
  | PickInstalled => Raised 19
  | PickAndRaise => Raised 7
  | EchoInstalled => Returned 2
  end.
Definition query_locals := [("x",ObjectValue 2)].
Definition query_call := Expr.Call (Expr.Global 0) [Expr.Local "x"].

Section Caller.
  Variable profile : measurement_profile.
  Variable mode : length_mode.
  Local Notation bodies := (nested_bodies profile).
  Local Notation runtime := (nested_runtime profile mode).
  Local Notation python := (block_participant runtime bodies).
  Local Notation m := (nested_calls profile mode).
  Local Notation api := (nested_api profile mode).
  Local Notation result := (tagged_exit ObjectValue).

  Lemma nested_echo w :
    effect_at (call m 8 [2]) w (Returned 2) w.
  Proof.
    intros out after. exact (native_echo_run nested_select python (reject_call 7)
      8 2 w out after).
  Qed.

  Lemma query_selected w :
    effect_at (call m (selected_target w) [2]) w (query_result w) EchoInstalled.
  Proof.
    have H := nested_builtin_result profile mode 2 w.
    destruct w; last apply nested_echo.
    all: destruct mode; exact H.
  Qed.

  Lemma query_dynamic w :
    expression_at api target_table query_locals query_call w
      (result (query_result w)) EchoInstalled.
  Proof.
    eapply exact_call with (f:=selected_target w) (xs:=[2]) (mid:=w) (ready:=w).
    - eapply exact_global with (name:=12) (out:=Returned (selected_target w)); first done.
      destruct profile; apply target_at.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply query_selected.
  Qed.

  (* The inline proof needs only the specialization evidence. It
     does not assume a pure measurement or a successful constructor. *)
  Lemma query_source w how post :
    evaluate_return api target_table query_locals how (nested_statement profile w) w post <->
      post (result (query_result w)) EchoInstalled.
  Proof.
    have H := exact_return _ _ _ _ _ _ _ how post (query_dynamic w).
    destruct profile; try exact H.
    eapply iff_trans; last exact H. symmetry.
    apply (specialization_source target_table query_locals _ nested_query
      (nested_public Inlined mode) cached_ints w eq_refl (nested_evidence Inlined mode w)).
    intros _ x t n mid _. exists (constructed n), mid. by apply cached_at.
  Qed.

  Theorem nested_result w :
    effect_at (call m 10 [2]) w (query_result w) EchoInstalled.
  Proof.
    apply (exact_block nested_select runtime bodies (callbacks (reject_call 7))
      (MeasureCaller w)).
    - done.
    - destruct w, profile; by eexists; reflexivity.
    - intros how post. apply query_source.
  Qed.

  (* After the edit, even though the same dictionary key is read,
     inlining the old implementation would lose the returned alias. *)
  Theorem rebound_is_not_length :
    ¬ builtin_length (nested_public profile mode) cached_ints 8.
  Proof.
    intros Hbuiltin. have H := proj1 (Hbuiltin 2 EchoInstalled (Returned 2) EchoInstalled)
      (proj2 (nested_echo EchoInstalled _ _) (conj eq_refl eq_refl)).
    apply (nested_boxed_at mode 2 EchoInstalled) in H as [Hbad _]. by destruct mode.
  Qed.
End Caller.

Theorem nested_profiles_agree first second mode w out after :
  call (nested_calls first mode) 10 [2] w out after <->
  call (nested_calls second mode) 10 [2] w out after.
Proof. by rewrite (nested_result first mode w) (nested_result second mode w). Qed.
