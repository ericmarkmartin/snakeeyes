From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback NativeStart NativePair NativeHistory
  NativeResume NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution CallbackProjection.

Local Open Scope nat_scope.

Definition log_retain (x : nat) (w : unit * list nat) := (w.1,x :: w.2).
Definition retained_result (fails : bool) (log : list nat) :=
  if fails then log else 11 :: log.

Section Nested.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation lifted := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant lifted bodies).
  Local Notation native := (methods ptr syms log_retain fallback).
  Definition nested_methods :=
    generated_methods (route_at depth) nested_api bodies fail ptr syms log_retain.
  Local Notation m := (stack_semantics nested_methods).

  (* The abstract program already fixes the result. Here we check the
     visible sequence of increments in the binding, and construct a
     specific depth bound rather than just asserting a bound exists. *)
  Definition has_trace f xs n out keep :=
    ∀ log σ, linked syms σ ->
      (∀ r next τ, call m f xs ((tt,log),σ) r ((tt,next),τ) -> r = out ∧ next = keep log) ∧
      (capacity σ n -> ∃ τ, call m f xs ((tt,log),σ) out ((tt,keep log),τ) ∧ preserved σ τ).

  Lemma trace_echo x : has_trace 15 [x] 1 (Returned x) (cons x).
  Proof.
    intros log σ Hlink. split.
    - intros r next τ. rewrite (call_selected m 15 [x] ((tt,log),σ) (NativeEntry Echo) eq_refl)
        (execute_echo choose python ptr syms log_retain fallback _ _ _ _ _ _ _ Hlink).
      by intros [-> [[= ->] _]].
    - intros Hroom. destruct (reserve_capacity (method_body syms Echo) NULL_loc (address_of ptr x)
        σ 0 eq_refl Hroom) as (a & b & hs & Hslots & _).
      destruct (resume_pair (method_body syms Echo) _ _ _ _ _ _ _ eq_refl Hslots
        (preserved_refl _)) as (τ & Hrelease & Hstable).
      exists τ. split; last done.
      rewrite (call_selected m 15 [x] ((tt,log),σ) (NativeEntry Echo) eq_refl)
        (execute_echo choose python ptr syms log_retain fallback _ _ _ _ _ _ _ Hlink).
      split; first done. split; first done. by exists a,b,hs.
  Qed.

  Lemma trace_missing : has_trace 8 [] 0 (Raised 7) id.
  Proof.
    intros log σ Hlink. split.
    - intros r next τ. rewrite (call_selected m 8 [] ((tt,log),σ) OtherEntry eq_refl)
        (unavailable_run choose python ptr (method_entry ptr syms)
          (method_import ptr syms log_retain) fallback).
      by intros [[[-> _] Hlog] _].
    - intros _. exists σ. split; last apply preserved_refl.
      rewrite (call_selected m 8 [] ((tt,log),σ) OtherEntry eq_refl)
        (unavailable_run choose python ptr (method_entry ptr syms)
          (method_import ptr syms log_retain) fallback). done.
  Qed.

  Lemma trace_relay x n out keep :
    has_trace x [] n out keep -> has_trace 10 [x] (S n) out keep.
  Proof.
    intros Hsub log σ Hlink. split.
    - intros r next τ. rewrite (call_selected m 10 [x] ((tt,log),σ) (NativeEntry Relay) eq_refl)
        (execute_relay choose python ptr syms log_retain fallback _ _ _ _ _ _ _ Hlink).
      intros (a & b & hs & mid & _ & Hcall & _).
      by apply (proj1 (Hsub log (entry_state σ hs) Hlink) r next mid).
    - intros Hroom. destruct (reserve_capacity (method_body syms Relay) NULL_loc (address_of ptr x)
        σ n eq_refl Hroom) as (a & b & hs & Hslots & Hnext).
      destruct (proj2 (Hsub log (entry_state σ hs) Hlink) Hnext) as (mid & Hcall & Hmid).
      destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
        as (τ & Hfree & Hstable).
      exists τ. split; last done.
      rewrite (call_selected m 10 [x] ((tt,log),σ) (NativeEntry Relay) eq_refl)
        (execute_relay choose python ptr syms log_retain fallback _ _ _ _ _ _ _ Hlink).
      by exists a,b,hs,mid.
  Qed.

  Lemma trace_redirect f xs g ys n out keep :
    (∀ w r u, call m f xs w r u <-> call m g ys w r u) ->
    has_trace g ys n out keep -> has_trace f xs n out keep.
  Proof.
    intros H Hnext log σ Hlink. destruct (Hnext log σ Hlink) as [Hall Hrun]. split.
    - intros r next τ. rewrite H. apply Hall.
    - intros Hspace. destruct (Hrun Hspace) as (τ & Hcall & Hstable). exists τ. by rewrite H.
  Qed.

  Lemma trace_chain n :
    n ≤ depth ->
    has_trace (thunk_id n) [] (S n) (nested_result fails) (retained_result fails).
  Proof.
    induction n as [|n IH]; intros H.
    - apply (trace_redirect _ _ (next_method fails 0).1 [(next_method fails 0).2]).
      + intros w r u. exact (nested_thunk depth fails lifted native 0 w r u H).
      + destruct fails; first by apply trace_relay, trace_missing. apply trace_echo.
    - apply (trace_redirect _ _ 10 [thunk_id n]).
      + intros w r u. exact (nested_thunk depth fails lifted native (S n) w r u H).
      + apply trace_relay. apply IH. lia.
  Qed.

  Theorem nested_trace :
    has_trace 13 [10;thunk_id depth] (S (S depth)) (nested_result fails) (retained_result fails).
  Proof.
    apply (trace_redirect _ _ 10 [thunk_id depth]).
    - exact (nested_outer depth fails lifted native).
    - by apply trace_relay, trace_chain.
  Qed.
End Nested.
