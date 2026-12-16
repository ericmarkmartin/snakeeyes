From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager Interop
  NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression FrameControl StackProgram
  GetterHeap ManagerHeap ManagerMethod ManagerStack ManagerSimple ManagerTrace
  ManagerReductions ShadowProgram.

Local Open Scope nat_scope.
Section Effects.
  Variable fails : bool.
  Local Notation calls t := (call (shadow_calls fails t)).
  Local Notation model := (shadow_model fails).
  Local Notation p := (shadow_stack fails).
  Local Notation native t := (callbacks (W:=access_state) (reject_call (scoped_error t))).

  Lemma shadow_echo_call t x w : effect_at (calls t 8 [x]) w (Returned x) w.
  Proof.
    intros r u. have Hsel : resolve (shadow_calls fails t) 8 [x] w = NativeEntry Echo by done.
    rewrite (call_selected _ _ _ _ _ Hsel). apply native_echo_run.
  Qed.

  Lemma shadow_capture w :
    effect_at (capture model 2) w (Returned (3,bound_exit w)) w.
  Proof.
    have Hbind := direct_binding_exact (shadow_config fails) p outer_scope direct_special.
    eapply (capture_at _ _ _ _ _ w w).
    - intros r t. by rewrite Hbind.
    - intros r t. by rewrite Hbind.
    - done.
  Qed.

  Lemma shadow_entry w :
    effect_at (invoke_enter model 3) w (shadow_reply fails w) Replaced.
  Proof.
    exact (value_method shadow_dispatch (shadow_api fails) (native outer_scope)
      w _ _ eq_refl (entry_effect_with (shadow_reply fails) w)).
  Qed.

  Lemma shadow_first :
    effect_at (enter_context model 2) (Installed false) (Returned (5,2)) Replaced.
  Proof.
    eapply (enter_success_at model 2 3 5 _ (Installed false)).
    - apply (shadow_capture (Installed false)).
    - apply (shadow_entry (Installed false)).
  Qed.

  Lemma shadow_abort :
    effect_at (enter_context model 2) (Installed true) (Raised 11) Replaced.
  Proof.
    eapply (enter_error_at model 2 3 5 _ (Installed true) 11 Replaced).
    - apply (shadow_capture (Installed true)).
    - apply (shadow_entry (Installed true)).
    - done.
  Qed.

  Lemma shadow_second :
    effect_at (enter_context model 2) Replaced
      (if fails then Raised 13 else Returned (14,6)) Replaced.
  Proof.
    have Hcall := shadow_entry Replaced. have Hcapture := shadow_capture Replaced. destruct fails.
    - eapply (enter_error_at _ _ 3 14 _ Replaced 13 Replaced);
        [exact Hcapture|done|done].
    - eapply (enter_success_at _ _ 3 14 _ Replaced); [exact Hcapture|done].
  Qed.

  (* Exit 14 is not callable. A pending error now replaces the
     answer returned by the first Echo call. *)
  Lemma shadow_reject :
    effect_at (leave_context model 14 (Returned 6)) Replaced (Raised 13) Replaced.
  Proof.
    have Hcall : effect_at (invoke_exit model 14 (exit_args model Replaced (Returned 6)))
        Replaced (Raised 13) Replaced.
    { intros r u.
      change (calls outer_scope 14 [12;12;12] Replaced r u <-> r = Raised 13 ∧ u = Replaced).
      have Hsel : resolve (shadow_calls fails outer_scope) 14 [12;12;12] Replaced =
        OtherEntry by done.
      rewrite (call_selected _ _ _ _ _ Hsel).
      apply (native_external_run shadow_dispatch (frame_participant (shadow_api fails) manager_bodies)
        (reject_call (scoped_error outer_scope))). }
    intros r u. by rewrite (leaving_at model _ _ _ _ _ Hcall).
  Qed.

  (* The original exit runs as a Python frame and calls Echo on
     the exception value while the inner handler is visible. *)
  Lemma shadow_suppress :
    effect_at (leave_context model 5 (@Raised nat nat 13))
      Replaced (Returned Suppressed) Replaced.
  Proof.
    have Hcall : effect_at (invoke_exit model 5 (exit_args model Replaced (@Raised nat nat 13)))
        Replaced (Returned 13) Replaced.
    { intros r u. transitivity (calls body_scope 8 [13] Replaced r u).
      - apply (saved_method shadow_dispatch (shadow_api fails) (native body_scope)
          18 13 19 Replaced eq_refl).
      - apply shadow_echo_call. }
    intros out u. rewrite (leaving_at model _ _ _ _ _ Hcall).
    change ((∃ v t, (v = Returned true ∧ t = Replaced) ∧ out = resolve_exception 13 v ∧ u = t)
      <-> out = Returned Suppressed ∧ u = Replaced).
    split; first by intros (v & t & [-> ->] & -> & ->).
    intros [-> ->]. by exists (Returned true),Replaced.
  Qed.
End Effects.
