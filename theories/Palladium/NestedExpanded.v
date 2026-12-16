From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Length NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionExact StackProgram Block BlockExact CloseRuns SavedGlobalModel SavedGlobalProgram
  BoxedModel BlockScalar BlockScalarRuns NestedMeasure.

Local Open Scope string_scope.

Definition nested_answer mode x w :=
  if Nat.eqb x 2 then snapshot_answer BoxSaved mode w else Raised 18.
Definition nested_after mode (x : nat) w :=
  if Nat.eqb x 2 then snapshot_world BoxSaved mode w else w.
Definition nested_arguments x := body_locals (returning open_measure) [3;x].

Section Expanded.
  Variable mode : length_mode.
  Local Notation api := (nested_api Expanded mode).
  Local Notation m := (nested_calls Expanded mode).
  Local Notation bodies := (nested_bodies Expanded).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation tag := (saved_value BoxSaved).

  Lemma expanded_switch w :
    effect_at (call m 3 [2]) w (switch_answer w) EchoInstalled.
  Proof.
    eapply (exact_block nested_select (boxed_api mode) bodies native MeasureSwitch).
    - done.
    - by eexists; reflexivity.
    - apply bind_return. eapply exact_get with (x:=2) (name:=13).
      + by apply exact_local.
      + by eapply exact_literal.
      + apply trigger_at.
  Qed.

  Lemma expanded_read x w :
    expression_at api nested_pool (nested_arguments x) (first_expression BoxSaved) w
      (tagged_exit tag (measure_result mode x w)) w.
  Proof. eapply exact_measure with (x:=x); first by apply exact_local. by intros. Qed.

  Lemma expanded_call n w :
    expression_at api nested_pool (("saved",tag n) :: nested_arguments 2) switch_call w
      (tagged_exit ObjectValue (switch_answer w)) EchoInstalled.
  Proof.
    eapply exact_call with (f:=3) (xs:=[2]).
    - by apply exact_local.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply expanded_switch.
  Qed.

  (* The actual body calls switch only on receiver 2. For every
     other input the first measurement fails before the invocation. *)
  Theorem expanded_length x w :
    effect_at (call m 5 [x]) w (nested_answer mode x w) (nested_after mode x w).
  Proof.
    apply (exact_closed (boxed_api mode) nested_select bodies native MeasureBuiltin
      5 [x] w _ _ open_measure [0] [3]).
    - exact closed_measure_ok.
    - done.
    - by eexists; reflexivity.
    - have Hread := expanded_read x w. unfold nested_answer, nested_after.
      destruct (Nat.eqb_spec x 2) as [->|Hother].
      + unfold snapshot_answer, snapshot_world, first_length.
        destruct (measure_result mode 2 w) as [n|err]; last (eapply bind_error; exact Hread).
        eapply bind_exact with (v:=tag n) (mid:=w); first exact Hread.
        have Hchange := expanded_call n w.
        destruct (switch_answer w) as [item|e]; last (eapply bind_error; exact Hchange).
        eapply bind_exact with (v:=ObjectValue item) (mid:=EchoInstalled); first exact Hchange.
        apply bind_return. eapply exact_box with (z:=length_Z n).
        * by apply exact_local.
        * apply cached_at.
      + have Hbad : measure_result mode x w = Raised 18.
        { destruct x as [|[|[|x]]]; done. }
        rewrite Hbad in Hread. eapply bind_error. exact Hread.
  Qed.
End Expanded.
