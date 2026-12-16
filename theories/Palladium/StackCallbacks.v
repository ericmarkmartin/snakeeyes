From Stdlib Require Import String.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride RetainedHook
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionHook ExpressionRelayHook FrameControl FrameCaller FrameSteps FrameStackRuns StackProgram StackRuns.

Inductive python_entry := CallerFrame | ReaderFrame.

(* The wrapper accepts any evaluated function and argument. The reader
   is available at the initial world only. This small dispatcher treats
   every unsupported arity or unregistered call as an error. *)
Definition callback_route (f : nat) (xs : list nat) (w : hook_world)
    : destination python_entry callback :=
  match xs with
  | [_;_] => if decide (f = 13) then PythonFrame CallerFrame else OtherEntry
  | [_] => if decide (f = 15) then NativeEntry Echo else
             if decide (f = 10) then NativeEntry Relay else OtherEntry
  | [] => match w with
          | HookWorld HookInstalled [] => if decide (f = 11) then PythonFrame ReaderFrame else OtherEntry
          | _ => OtherEntry
          end
  | _ => OtherEntry
  end.

Definition callback_bodies key : expression_body string nat :=
  match key with CallerFrame => caller_body 14 | ReaderFrame => read_body end.

Lemma callback_arity f xs w k :
  callback_route f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  destruct xs as [|x [|y [|z xs]]]; first by destruct w as [[] [|a es]]; simpl; repeat case_match.
  - by exists x.
  - simpl. by case_match.
  - done.
Qed.

Lemma callback_caller f xs w :
  callback_route f xs w = PythonFrame CallerFrame -> ∃ fn x, xs = [fn;x].
Proof.
  destruct xs as [|x [|y [|z xs]]]; first by destruct w as [[] [|a es]]; simpl; repeat case_match.
  - simpl. by repeat case_match.
  - by exists x, y.
  - done.
Qed.

Lemma callback_reader f xs w :
  callback_route f xs w = PythonFrame ReaderFrame -> xs = [] ∧ w = hook_start.
Proof.
  destruct xs as [|x [|y [|z xs]]]; first by destruct w as [[] [|a es]]; simpl; repeat case_match.
  - simpl. by repeat case_match.
  - simpl. by case_match.
  - done.
Qed.

Section Executions.
  Variable model : lookup_model hook_world nat unit.
  Definition callback_program := stack_program callback_route (field_api model) callback_bodies 7.
  Definition callback_semantics := stack_semantics callback_program.
  Definition callback_api := replace_calls (field_api model) (call callback_semantics).
  Local Notation m := callback_semantics.
  Local Notation p := callback_program.
  Local Notation py := (frame_participant (field_api model) callback_bodies).

  Lemma run_caller_frame f fn x w out after :
    enter m (PythonFrame CallerFrame) f [fn;x] w out after <->
      call m fn [x] w out after.
  Proof.
    transitivity (frame_execution (caller_body 14) callback_api [fn;x] w out after).
    { apply (executed_python callback_route (field_api model) callback_bodies
        (callbacks (reject_call 7)) CallerFrame). }
    exact (caller_body_execution callback_api 14 fn x w out after).
  Qed.

  Lemma run_reader_frame f out after :
    enter m (PythonFrame ReaderFrame) f [] hook_start out after <->
      frame_execution read_body (field_api model) [] hook_start out after.
  Proof.
    transitivity (frame_execution read_body callback_api [] hook_start out after).
    { apply (executed_python callback_route (field_api model) callback_bodies
        (callbacks (reject_call 7)) ReaderFrame). }
    change (frame_execution read_body callback_api [] hook_start out after <->
      frame_execution read_body (field_api model) [] hook_start out after).
    by rewrite !(frame_execution_source _ _ _ _ _ _ _ compile_read).
  Qed.

  Theorem call_via_caller fn x w out after :
    call m 13 [fn;x] w out after <-> call m fn [x] w out after.
  Proof. exact (run_caller_frame 13 fn x w out after). Qed.

  Theorem stack_echo_call x w out after :
    call m 13 [15;x] w out after <-> out = Returned x ∧ after = w.
  Proof.
    rewrite call_via_caller.
    exact (native_echo_run callback_route py (reject_call 7) 15 x w out after).
  Qed.

  Theorem stack_relay_call out after :
    call m 13 [10;11] hook_start out after <->
    frame_execution read_body (field_api model) [] hook_start out after.
  Proof.
    rewrite call_via_caller. transitivity (call m 11 [] hook_start out after).
    - exact (native_relay_run callback_route py (reject_call 7) 10 11 hook_start out after).
    - exact (run_reader_frame 11 out after).
  Qed.

  Corollary stack_relay_trace expected final :
    effect_at (get model Attribute 2 6) hook_start expected final ->
    ∀ out after, stack_terminates p (Dispatching 13 [10;11] []) (hook_start,None) out after <->
      out = name_exception (λ _ : unit, 7) expected ∧ after = final.
  Proof.
    intros Hlookup out after. rewrite call_termination. change (call m 13 [10;11] hook_start out after <->
      out = name_exception (λ _ : unit, 7) expected ∧ after = final).
    rewrite stack_relay_call.
    by apply read_execution.
  Qed.
End Executions.
