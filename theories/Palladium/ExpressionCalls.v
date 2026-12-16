From Stdlib Require Import String ssreflect.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionRuns ExpressionEffects.

Local Open Scope string_scope.

Definition return_call {Name} (fn arg : Name) :=
  Expr.Return (Expr.Call (Expr.Local fn) [Expr.Local arg]).
Definition caller_frame {Id} (name : string) (f x : Id) :=
  [(name, ObjectValue f); ("x", ObjectValue x)].
Definition caller_code := [ReadLocal 0; ReadLocal 1; InvokeObject 1].

Example lower_echo :
  lower_return (Layout ["echo"; "x"] 0 0) (return_call "echo" "x") = Some caller_code.
Proof. reflexivity. Qed.
Example lower_relay :
  lower_return (Layout ["relay"; "x"] 0 0) (return_call "relay" "x") = Some caller_code.
Proof. reflexivity. Qed.

Section LocalCall.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable fn arg : Name.
  Variable f x : Id.
  Hypothesis Hfn : fetch fn locals = Some (ObjectValue f).
  Hypothesis Harg : fetch arg locals = Some (ObjectValue x).

  Theorem evaluate_local_call mode w post :
    evaluate_return api table locals mode (return_call fn arg) w post <->
    observe_effect mode (call_object api f [x]) w
      (λ v, post (Returned (ObjectValue v))) (λ e, post (Raised e)).
  Proof.
    cbn [return_call evaluate_return evaluate evaluate_all followed].
    rewrite Hfn Harg /= !observe_success.
    exact (observe_lift ObjectValue (call_object api f [x]) mode w
      (λ v, post (Returned v)) (λ e, post (Raised e))).
  Qed.

  Variable code : list instruction.
  Hypothesis lowered :
    lower_return (frame_layout table locals) (return_call fn arg) = Some code.
  Local Notation lang := (expression_machine api table locals.*2).
  Local Notation start := (Evaluating [] code).
  Local Notation exit := (tagged_exit ObjectValue (Id:=Id)).
  Local Notation op := (call_object api f [x]).

  (* The universal and existential directions matter separately. A
     callable with no enabled return or exception cannot establish
     safety by vacuity. *)
  Theorem local_call_safe w post :
    adequate (Λ:=lang) NotStuck start (w,None) post <->
    (∃ out after, op w out after) ∧
      ∀ out after, op w out after -> post (exit out) (after,pending out).
  Proof.
    rewrite -(lower_return_safe _ _ _ _ _ lowered) evaluate_local_call.
    split; intros [Hprogress Hstep]; split; first done; try done.
    all: intros [v|e] after Hrun; exact (Hstep _ _ Hrun).
  Qed.

  Theorem local_call_possible w out after :
    (∃ k, nsteps (Λ:=lang) k ([start],(w,None)) []
      ([Complete (exit out)],(after,pending out))) <-> op w out after.
  Proof.
    rewrite -(lower_return_possible _ _ _ _ _ lowered) evaluate_local_call.
    split.
    - intros ([v|e] & next & Hstep & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out, after. split; first done. by destruct out.
  Qed.
End LocalCall.

Section Registered.
  Context {W Id Frame : Type}.
  Variable identify : Id -> W -> destination Frame callback.
  Variable execute : Frame -> positional W Id Id.
  Variable fallback : positional W Id Id.
  Variable api : expression_runtime W Id.
  Hypothesis registered : call_object api = call (registry identify execute fallback).
  Local Notation table := (Pools (Id:=Id) [] []).
  Local Notation machine f x := (expression_machine api table [ObjectValue f; ObjectValue x]).
  Local Notation start := (Evaluating [] caller_code).

  Theorem compiled_echo f x w :
    identify f w = NativeEntry Echo ->
    adequate (Λ:=machine f x) NotStuck start (w,None)
      (λ result state, result = Returned (ObjectValue x) ∧ state = (w,None)) ∧
    ∃ k, nsteps (Λ:=machine f x) k ([start],(w,None)) []
      ([Complete (Returned (ObjectValue x))],(w,None)).
  Proof.
    intros Hf. split.
    - apply (proj2 (@local_call_safe string String.string_dec W Id api table (caller_frame "echo" f x)
        "echo" "x" f x eq_refl eq_refl _ lower_echo w _)).
      rewrite registered. split.
      + exists (Returned x), w. by apply enter_echo.
      + intros out after Hrun.
        by apply (enter_echo _ _ _ _ _ _ _ _ Hf) in Hrun as [-> ->].
    - apply (proj2 (@local_call_possible string String.string_dec W Id api table (caller_frame "echo" f x)
        "echo" "x" f x eq_refl eq_refl _ lower_echo w (Returned x) w)).
      rewrite registered. by apply enter_echo.
  Qed.

  Theorem compiled_relay f x w frame post :
    identify f w = NativeEntry Relay -> identify x w = PythonFrame frame ->
    adequate (Λ:=machine f x) NotStuck start (w,None) post <->
      (∃ out after, execute frame x [] w out after) ∧
      ∀ out after, execute frame x [] w out after ->
        post (tagged_exit ObjectValue out) (after,pending out).
  Proof.
    intros Hf Hx. rewrite (@local_call_safe string String.string_dec W Id api table (caller_frame "relay" f x)
      "relay" "x" f x eq_refl eq_refl _ lower_relay w post) registered.
    have Heq := reenter_python identify execute fallback f x w frame.
    split; intros [(out & after & Hstep) Hpost]; split.
    - exists out, after. by apply Heq.
    - intros v next Hrun. apply Hpost. by eapply Heq.
    - exists out, after. by eapply Heq.
    - intros v next Hrun. apply Hpost. by apply Heq.
  Qed.

  Theorem relay_exit f x w frame out after :
    identify f w = NativeEntry Relay -> identify x w = PythonFrame frame ->
    (∃ k, nsteps (Λ:=machine f x) k ([start],(w,None)) []
      ([Complete (tagged_exit ObjectValue out)],(after,pending out))) <->
    execute frame x [] w out after.
  Proof.
    intros Hf Hx. rewrite (@local_call_possible string String.string_dec W Id api table (caller_frame "relay" f x)
      "relay" "x" f x eq_refl eq_refl _ lower_relay w out after) registered.
    by apply reenter_python.
  Qed.
End Registered.
