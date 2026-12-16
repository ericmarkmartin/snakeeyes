From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Length Integral Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionLength SavedGlobalModel.

(* Extend the rebinding example with a particular implementation of
   target. 17 is the cached int object for 7. The argument, measure,
   and integer-construction failures are three distinct identities. *)
Inductive length_mode := CacheHit | BadSize | OutOfMemory.
Definition cached_ints : integral_model binding_state nat nat := {|
  integer_payload := λ _ x, if Nat.eqb x 17 then Some 7%Z else None;
  invoke_index := λ _, impossible_effect;
  raise_integer := λ _ w e after, e = 18 ∧ after = w;
  build_int := λ z w r after,
    r = (if Z.eqb z 7 then Returned 17 else Raised 19) ∧ after = w;
  exact_integer := λ _ x, x = 17;
  boolean := λ b, if b then 20 else 21
|}.
Definition cached_value := make_length (m:=1000) 7 ltac:(lia).
Definition uncached_value := make_length (m:=1000) 300 ltac:(lia).
Definition measure_result mode x w : api_result (length_value 1000) nat :=
  match x, w, mode with
  | 2, EchoInstalled, CacheHit => Returned cached_value
  | 2, EchoInstalled, BadSize => Raised 18
  | 2, _, _ => Returned uncached_value
  | _, _, _ => Raised 18
  end.
Definition graph_length mode x : effect binding_state (length_value 1000) nat :=
  λ w r after, r = measure_result mode x w ∧ after = w.
Definition boxed_api mode :=
  ExpressionRuntime read_target (generic_get switch_attributes)
    (λ _ _, impossible_effect) 1000%Z (graph_length mode) (box_integer cached_ints).

Definition constructed (n : length_value 1000) : api_result nat nat :=
  if Z.eqb (length_Z n) 7 then Returned 17 else Raised 19.

Lemma cached_at n w :
  effect_at (box_length cached_ints n) w (constructed n) w.
Proof.
  intros out after. unfold box_length, box_integer, construct, constructed.
  cbn [cached_ints build_int].
  split; first by intros [H _]. intros [-> ->]. split; first done.
  destruct (Z.eqb_spec (length_Z n) 7) as [Hz|Hz]; last done. by rewrite Hz.
Qed.

Lemma cached_progress mode : can_box_lengths (boxed_api mode) cached_ints.
Proof.
  intros x w n mid _. exists (constructed n), mid. by apply cached_at.
Qed.

Definition length_reply mode : api_result nat nat :=
  match mode with CacheHit => Returned 17 | BadSize => Raised 18 | OutOfMemory => Raised 19 end.

Lemma measured_after_switch mode :
  effect_at (boxed_size cached_ints (graph_length mode) 2)
    EchoInstalled (length_reply mode) EchoInstalled.
Proof.
  destruct mode.
  - eapply chain_success_at with (value:=cached_value) (mid:=EchoInstalled);
      [by intros|apply cached_at].
  - apply chain_error_at. by intros.
  - eapply chain_success_at with (value:=uncached_value) (mid:=EchoInstalled);
      [by intros|apply cached_at].
Qed.

(* A stale measurement would force a construction failure even in the
   success profile. Only the callee has been captured before switch. *)
Lemma measured_before_switch mode abort :
  effect_at (boxed_size cached_ints (graph_length mode) 2)
    (original_binding abort) (Raised 19) (original_binding abort).
Proof.
  eapply chain_success_at with (value:=uncached_value) (mid:=original_binding abort);
    [by destruct abort; intros|apply cached_at].
Qed.
