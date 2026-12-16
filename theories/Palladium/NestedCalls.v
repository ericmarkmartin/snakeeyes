From Stdlib Require Import String ssreflect Lia.
From stdpp Require Import list numbers.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameStackRuns FrameCaller FrameThunk StackProgram.

(* The caller runs relay(thunk n). Each thunk calls relay with the
   next thunk down. At depth zero either call echo(11) or ask relay
   to call an unsupported object. No callable gets a special syntax. *)
Inductive nest_key := Outer | Thunk (i : nat).
Definition thunk_id n := 16 + n.
Definition thunk_code_id depth n := 17 + depth + n.
Definition next_method (fails : bool) n :=
  match n with
  | 0 => if fails then (10,8) else (15,11)
  | S j => (10,thunk_id j)
  end.
Definition nested_bodies depth fails (key : nest_key) : expression_body string nat :=
  match key with
  | Outer => caller_body 14
  | Thunk n => thunk_body (thunk_code_id depth n) (next_method fails n).1 (next_method fails n).2
  end.
Definition nested_route (depth f : nat) (xs : list nat) : destination nest_key callback :=
  match xs with
  | [_;_] => if bool_decide (f = 13) then PythonFrame Outer else OtherEntry
  | [_] => if bool_decide (f = 15) then NativeEntry Echo else
            if bool_decide (f = 10) then NativeEntry Relay else OtherEntry
  | [] => if bool_decide (16 ≤ f ∧ f ≤ thunk_id depth) then PythonFrame (Thunk (f - 16))
          else OtherEntry
  | _ => OtherEntry
  end.

Lemma nested_arity depth f xs k :
  nested_route depth f xs = NativeEntry k -> ∃ x, xs = [x].
Proof.
  destruct xs as [|x [|y [|z xs]]]; [|by exists x| |]; simpl; by repeat case_match.
Qed.

Lemma route_thunk depth n :
  n ≤ depth -> nested_route depth (thunk_id n) [] = PythonFrame (Thunk n).
Proof.
  intros H. unfold nested_route, thunk_id. case_bool_decide; last lia.
  replace (16 + n - 16) with n by lia. done.
Qed.

Section Frames.
  Context {W C K : Type}.
  Variable depth : nat.
  Variable fails : bool.
  Variable api : expression_runtime W nat.
  Variable native : participant W nat nat (option callback) C K.
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation choose := (λ f xs (_ : W), nested_route depth f xs).
  Local Notation python := (frame_participant api bodies).
  Local Notation m := (stack_semantics (mixed choose python native)).

  Lemma nested_outer w r u :
    call m 13 [10;thunk_id depth] w r u <-> call m 10 [thunk_id depth] w r u.
  Proof.
    rewrite (call_selected m 13 [10;thunk_id depth] w (PythonFrame Outer) eq_refl)
      (executed_python choose api bodies native).
    exact (caller_body_execution (replace_calls api (call m)) 14 10 (thunk_id depth) w r u).
  Qed.

  Lemma nested_thunk n w r u :
    n ≤ depth ->
    (call m (thunk_id n) [] w r u <->
     call m (next_method fails n).1 [(next_method fails n).2] w r u).
  Proof.
    intros H. rewrite (call_selected m (thunk_id n) [] w _ (route_thunk depth n H))
      (executed_python choose api bodies native).
    exact (thunk_execution (replace_calls api (call m)) (thunk_code_id depth n)
      (next_method fails n).1 (next_method fails n).2 w r u).
  Qed.
End Frames.

Definition nested_api : expression_runtime unit nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 0%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition route_at depth f xs (_ : unit) := nested_route depth f xs.
Definition nested_result (fails : bool) : api_result nat nat :=
  if fails then Raised 7 else Returned 11.

Section Program.
  Variable depth : nat.
  Variable fails : bool.
  Local Notation choose := (route_at depth).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation python := (frame_participant nested_api bodies).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation native := (callbacks fail).
  Definition nested_program := stack_program choose nested_api bodies 7.
  Local Notation m := (stack_semantics nested_program).

  Lemma nested_relay x r :
    call m 10 [x] tt r tt <-> call m x [] tt r tt.
  Proof.
    rewrite (call_selected m 10 [x] tt (NativeEntry Relay) eq_refl).
    apply (native_relay_run choose python fail).
  Qed.

  Lemma nested_chain n r :
    n ≤ depth -> (call m (thunk_id n) [] tt r tt <-> r = nested_result fails).
  Proof.
    induction n as [|n IH]; intros H;
      rewrite (nested_thunk depth fails nested_api native _ _ _ _ H).
    - change (call m (next_method fails 0).1 [(next_method fails 0).2] tt r tt <-> r = nested_result fails).
      destruct fails.
      + change (call m 10 [8] tt r tt <-> r = Raised 7). rewrite nested_relay.
        rewrite (call_selected m 8 [] tt OtherEntry eq_refl) (native_external_run choose python fail).
        unfold reject_call. naive_solver.
      + change (call m 15 [11] tt r tt <-> r = Returned 11).
        rewrite (call_selected m 15 [11] tt (NativeEntry Echo) eq_refl) (native_echo_run choose python fail).
        unfold succeed. naive_solver.
    - change (call m 10 [thunk_id n] tt r tt <-> r = nested_result fails). rewrite nested_relay. apply IH. lia.
  Qed.

  Theorem nested_exact r :
    call m 13 [10;thunk_id depth] tt r tt <-> r = nested_result fails.
  Proof.
    rewrite (nested_outer depth fails nested_api native) nested_relay. by apply nested_chain.
  Qed.
End Program.
