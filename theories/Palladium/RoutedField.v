From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeExamples
  NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEval ExpressionEffects ExpressionFrame
  ExpressionExact FrameControl FrameSteps FrameStackRuns StackProgram FlowPath FieldPath
  ArgumentPath SavedGlobalModel SavedGlobalProgram CallbackFrames.

Local Open Scope string_scope.

Module FieldDispatch.
  (* def routed(use, x): return use(use(x).trigger)
     The outer callee is evaluated first. Dispatch still occurs after
     evaluating the entire argument, including the data descriptor. *)
  Definition receive := Expr.Call (Expr.Local "use") [Expr.Local "x"].
  Definition field := Expr.GetAttr receive (Expr.NameLiteral 0).
  Definition term := Expr.Call (Expr.Local "use") [field].
  Definition body := Body 4 ["use";"x"] trigger_table (Expr.Return term).
  Definition inputs := [8;2].
  Definition ops := [ReadLocal 0; ReadLocal 0; ReadLocal 1; InvokeObject 1;
    LoadNameLiteral 0; LookupAttribute; InvokeObject 1].
  Lemma lowered : lower_frame body inputs = Some ops.
  Proof. done. Qed.

  Section Generic.
    Context {V : Type}.
    Variable api : expression_runtime V nat.
    Local Notation invoke x := (call_object api 8 [x]).
    Definition read := chain (invoke 2) (λ x,lookup_field api x 13).
    Definition action := chain read (λ y,invoke y).

    Lemma execution w r t :
      frame_execution body api inputs w r t <-> action w r t.
    Proof.
      apply (frame_path_execution api body inputs term w action w);
        [by exists ops; apply lowered|done|].
      eapply arguments_call_path with (f:=8) (mid:=w) (args:=[read]);
        [by apply exact_local| |done].
      constructor; last constructor. intros v.
      eapply saved_field_path with (n:=13) (read:=invoke 2) (u:=v).
      - eapply invoke_path with (fn:=8) (mid:=v); first by apply exact_local.
        by eapply exact_cons; [apply exact_local|apply exact_no_args].
      - intros x u H. by apply (exact_literal _ _ _ _ _ trigger_key).
      - done.
    Qed.
  End Generic.

  Definition select (f : nat) (xs : list nat) (_ : binding_state) : destination unit callback :=
    if bool_decide (f = 3 ∧ xs = inputs) then PythonFrame tt else
    if bool_decide (f = 8 ∧ List.length xs = 1) then NativeEntry Echo else OtherEntry.
  Definition bodies (_ : unit) := body.
  Definition public := stack_program select binding_api bodies 7.
  Definition calls := stack_semantics public.
  Definition actual := replace_calls binding_api (call calls).
  Definition code (_ : callback) := 6.
  Definition routed enabled :=
    PythonCallbacks.program select binding_api bodies (reject_call 7) code enabled.

  Lemma unary f xs w k :
    select f xs w = NativeEntry k -> ∃ x, xs = [x].
  Proof.
    unfold select. case_bool_decide as Hmain; first done. case_bool_decide as H; last done.
    destruct H as [_ Hlen]. destruct xs as [|x [|y ys]]; try done. by exists x.
  Qed.

  Lemma echo w : effect_at (call calls 8 [2]) w (Returned 2) w.
  Proof.
    intros r t. rewrite (call_selected calls 8 [2] w (NativeEntry Echo) eq_refl).
    apply (native_echo_run select (frame_participant binding_api bodies) (reject_call 7)).
  Qed.

  Lemma read_at w : effect_at (read actual) w (switch_answer w) EchoInstalled.
  Proof. eapply chain_success_at; [exact (echo w)|exact (trigger_at w)]. Qed.

  Theorem exact_call w : effect_at (call calls 3 inputs) w (switch_answer w) EchoInstalled.
  Proof.
    intros r t. rewrite (call_selected calls 3 inputs w (PythonFrame tt) eq_refl)
      (executed_python select binding_api bodies (callbacks (reject_call 7))).
    rewrite (execution actual). have H := read_at w.
    destruct w.
    - eapply chain_success_at; [exact H|exact (echo _)].
    - eapply chain_error_at. exact H.
    - eapply chain_success_at; [exact H|exact (echo _)].
  Qed.
End FieldDispatch.
