From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution.
From SnakeEyes.Palladium Require Import ExpressionFrame FrameChecked StackWP StackGraph
  StackProgram StackRuns CallbackFrames CallbackFrameSafety NestedCalls NestedGraph.

(* Leave the caller, each suspended thunk, and the exception path
   unchanged. Two unused rows in the same heap serve as code objects. *)
Definition callback_code_id tag := match tag with Echo => 12 | Relay => 9 end.
Definition framed_route depth := PythonCallbacks.select (route_at depth).
Definition framed_bodies depth fails :=
  PythonCallbacks.extend (nested_bodies depth fails) callback_code_id.
Definition framed_program depth fails :=
  PythonCallbacks.program (route_at depth) nested_api (nested_bodies depth fails)
    (reject_call 7) callback_code_id.

Section Comparison.
  Variable depth : nat.
  Variable fails : bool.
  Variable use_python : PythonCallbacks.policy unit nat.
  Local Notation p := (framed_program depth fails use_python).
  Local Notation m := (stack_semantics p).
  Local Notation args := [10;thunk_id depth].

  Lemma framed_calls f xs w r t :
    call m f xs w r t <-> call (stack_semantics (nested_program depth fails)) f xs w r t.
  Proof. apply PythonCallbacks.equivalent. Qed.

  Lemma framed_exact r :
    call m 13 args tt r tt <-> r = nested_result fails.
  Proof. rewrite framed_calls. apply nested_exact. Qed.

  Lemma framed_returns r :
    stack_terminates p (Dispatching 13 args []) (tt,None) r tt <-> r = nested_result fails.
  Proof. rewrite call_termination. apply framed_exact. Qed.

  (* We can change the dispatch policy even with a nonempty stack.
     Frames already running use their original code and saved inputs. *)
  Lemma framed_switch other q σ out t :
    stack_terminates p q σ out t <->
    stack_terminates (framed_program depth fails other) q σ out t.
  Proof. unfold framed_program. by rewrite !PythonCallbacks.ongoing. Qed.

  Lemma framed_arity f xs w tag :
    framed_route depth use_python f xs w = NativeEntry tag -> ∃ x, xs = [x].
  Proof. apply callback_arity. intros g ys v k. apply nested_arity. Qed.

  Lemma framed_available tag f x w :
    route_at depth f [x] w = NativeEntry tag ->
    use_python tag f x w = true -> live (nest_heap depth w) (callback_code_id tag).
  Proof. intros _ _. apply nest_live. destruct tag; simpl; lia. Qed.

  Lemma framed_checks key f xs w :
    framed_route depth use_python f xs w = PythonFrame key ->
    check_frame (framed_bodies depth fails key) (length xs) = true ∧
    Forall (live (nest_heap depth w)) (body_roots (framed_bodies depth fails key)).
  Proof. apply callback_checks; [apply nest_checks|apply framed_available]. Qed.

  Theorem framed_safe :
    adequate (Λ:=stack_language p) NotStuck (Dispatching 13 args []) (tt,None)
      (λ out σ, out = nested_result fails ∧ σ.2 = pending out ∧
        stack_graph_exit m (nest_heap depth) 13 args tt out σ.1).
  Proof.
    destruct (callback_frames_safe (route_at depth) (nested_bodies depth fails)
      callback_code_id use_python (nest_heap depth) (λ f xs _, nested_arity depth f xs)
      (nest_checks depth fails) framed_available nested_api 7 13 args tt
      (λ w, nest_live depth w 7 ltac:(lia)) (nest_closed depth tt) (nest_inputs depth tt))
      as [Hrun Hsafe].
    constructor; last done. intros rest [[] pending'] out Hsteps.
    specialize (Hrun rest _ out Hsteps). split; last done.
    apply framed_exact. exact (proj1 (proj2 Hrun)).
  Qed.
End Comparison.

Lemma framed_all_python depth f xs w tag :
  framed_route depth PythonCallbacks.all f xs w ≠ NativeEntry tag.
Proof.
  intros H. destruct (framed_arity depth _ f xs w tag H) as (x & ->).
  have Hr := PythonCallbacks.kept_native _ _ _ _ _ _ H.
  unfold framed_route in H. by rewrite (PythonCallbacks.redirected _ _ _ _ _ _ Hr) in H.
Qed.

(* The very same relay object can take either path in one invocation
   of the client. Arg 16 is the innermost thunk and 17 its caller. *)
Definition alternate : PythonCallbacks.policy unit nat :=
  λ tag _ x _, match tag with Echo => false | Relay => Nat.even x end.

Example alternate_paths :
  framed_route 1 alternate 10 [17] tt = NativeEntry Relay ∧
  framed_route 1 alternate 10 [16] tt = PythonFrame (inr Relay) ∧
  framed_route 1 alternate 10 [8] tt = PythonFrame (inr Relay) ∧
  framed_route 1 alternate 8 [] tt = OtherEntry.
Proof. done. Qed.
