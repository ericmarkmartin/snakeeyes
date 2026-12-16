From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  OpenExecution LocalNative NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionIdentity FrameControl
  LocalFrame Invocation.

Section Callbacks.
  Context {W Id E Frame A B : Type}.
  Variable python : participant W Id E Frame A B.
  Variable fallback : positional W Id E.
  Variable calls : positional W Id E.
  Local Notation run := (invoke_body python (callbacks fallback) calls).

  Lemma invoke_echo f x w out after :
    run (NativeEntry Echo) f [x] w out after <-> succeed x w out after.
  Proof.
    change (local_entry (callbacks fallback) calls (Some Echo) f [x] w out after <-> succeed x w out after).
    rewrite entry_with_calls. apply native_echo_run.
  Qed.

  Lemma invoke_relay f x w out after :
    run (NativeEntry Relay) f [x] w out after <-> calls x [] w out after.
  Proof.
    change (local_entry (callbacks fallback) calls (Some Relay) f [x] w out after <-> calls x [] w out after).
    rewrite entry_with_calls native_relay_run. apply called.
  Qed.
End Callbacks.

Section Identity.
  Context {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable test : invocation_guard W Id Frame callback.
  Variable fallback : positional W Id Id.
  Local Notation python := (frame_participant api bodies).

  (* The optimized host may respond immediately only when this
     invocation really selects an identity frame. The closure's
     behavior at some previous lookup is irrelevant. *)
  Theorem echo_evidence :
    (∀ f xs w key, test f xs w = Some key ->
      ∃ x frame code, xs = [x] ∧ key = NativeEntry Echo ∧
        choose f xs w = PythonFrame frame ∧ bodies frame = identity_body code) ->
    ∀ calls, invocation_evidence choose test python (callbacks fallback) calls.
  Proof.
    intros H calls f xs w key Htest out after.
    destruct (H _ _ _ _ Htest) as (x & frame & code & -> & -> & Hchoice & Hbody).
    by rewrite Hchoice invoke_echo invoke_frame Hbody identity_execution.
  Qed.
End Identity.
