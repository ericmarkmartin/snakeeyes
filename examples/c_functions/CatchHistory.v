From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager Errors.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame ExpressionProduct
  FrameControl StackFailure StatementSlots Statements StatementCheck StatementRecovery
  StatementCalls StatementRaise CatchOverlay CatchDecision CatchPattern CatchJobs CatchSource CatchHeap
  CatchProgram CatchCalls CatchGuards CatchResult.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds ServiceCallbacks WithHistory StatementHistory CatchBindings.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The decision consumes the target. If evaluation or validation
   failed there is no matching suite and no further test. *)
Section History.
  Context {W Id : Type}.
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable policy : catch_policy V Id.
  Variable e : Id.
  Variable target : list Id -> effect V Id Id.
  Variable choose : bool -> local_effect V Id Id Id.
  Variable xs : list Id.
  Local Notation test := (test_catch policy e target xs).
  Local Notation act := (select_catch policy e target choose xs).

  Lemma history_select w n r mid k out u :
    history syms test w n r mid ->
    (match r with
      | Returned b => history syms (choose b xs) mid k out u
      | Raised z => k = 0 ∧ out = (xs,Raised z) ∧ u = mid
      end) ->
    history syms act w (Nat.max n k) out u.
  Proof.
    intros Hfirst Hnext.
    pose (resume := λ answer : api_result bool Id,
      match answer with
      | Returned b => choose b xs
      | Raised z => λ v reply t, reply = (xs,Raised z) ∧ t = v
      end).
    apply (history_redirect _ _ (then_history test resume) _ w).
    - intros σ a t.
      split; intros (b & v & H & Htail); exists b,v; split; first done; by destruct b.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hfirst).
      destruct r as [b|z]; first done.
      destruct Hnext as [-> [-> ->]]. by apply history_local.
  Qed.
End History.

Lemma history_overlay_decision {W Id Aux} syms (policy : catch_policy W Id) e x
    (w : W) (log : Aux) r t :
  effect_at (decide_catch policy e x) w r t ->
  history syms (decide_catch (overlay_policy erase service_fixed policy) e x)
    (w,log) 0 r (t,log).
Proof.
  intros H. apply history_local. intros σ a [[u l] τ].
  rewrite overlay_decision. unfold erase, service_fixed. cbn [fst snd]. split.
  - intros [Hrun Hp]. apply H in Hrun as [-> ->].
    destruct r; [by injection Hp as -> -> ->|by destruct Hp as [-> ->]].
  - intros [-> [= -> -> ->]]. split; first by apply H.
    destruct r as [b|z]; last done.
    have Hrun : decide_catch policy e x w (Returned b) t by apply H.
    by destruct (match_accepted _ _ _ _ _ _ Hrun) as [-> _].
Qed.

Definition guard_slots f : nat := if bool_decide (f = 8) then 1 else 0.
Definition guard_log f x (log : list nat) :=
  if bool_decide (f = 8) then x::log else log.

Section Calls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api := (catch_effective ptr syms).
  Local Notation methods_at t := (stack_semantics (catch_stack_c ptr syms t)).
  Local Notation select := (method_select (Aux:=list nat) route_guard).
  Local Notation python := (frame_participant catch_interpreter no_frames).
  Local Notation fallback t := (extended_fallback (Aux:=list nat) (rejected_call (call_failure t))).
  Local Notation hist := (history syms).
  Local Notation locals xs := (zip catch_names (body_inputs xs)).

  Lemma guard_history s f x w log :
    hist (call (methods_at s) f [x]) (w,log) (guard_slots f) (call_answer s f x)
      (call_after s f w,guard_log f x log).
  Proof.
    rewrite /guard_slots /guard_log /call_answer /call_after.
    case_bool_decide as Hf.
    - subst f. by apply (bound_echo select python ptr syms log_hold (fallback s)).
    - apply history_local. intros σ r [[u l] τ].
      have Hsel : resolve (methods_at s) f [x] ((w,log),σ) = OtherEntry.
      { change (route_guard f [x] w = OtherEntry). unfold route_guard. case_bool_decide; naive_solver. }
      rewrite (call_selected _ _ _ _ _ Hsel).
      rewrite (unavailable_run select python ptr (method_entry ptr syms)
        (method_import ptr syms log_hold) (fallback s)).
      rewrite /extended_fallback /extend_effect /rejected_call /call_failure.
      cbn [fst snd]. destruct (visible_handler s) as [e|].
      + split; first by intros [[(z & [-> ->] & ->) ->] ->].
        intros [-> [= -> -> ->]]. split; last done. split; last done. by exists 17.
      + split; first by intros [[(z & [-> ->] & ->) ->] ->].
        intros [-> [= -> -> ->]]. split; last done. split; last done. by exists 13.
  Qed.

  Local Notation expr names fn arg :=
    (statement_expression (api caught) catch_table names (return_call fn arg)).
  Local Notation test names fn arg := (test_catch (catch_policy_at caught) 13 (expr names fn arg)).

  Lemma guard_history_for (names : list string) xs fn arg f x log :
    fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
    fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    hist (test names fn arg xs) (unlinked,log) (guard_slots f) (first_decision f x).1
      ((first_decision f x).2,guard_log f x log).
  Proof.
    intros Hf Hx.
    have Htarget : hist (expr names fn arg xs) (unlinked,log) (guard_slots f)
        (call_answer caught f x) (call_after caught f unlinked,guard_log f x log).
    { refine (history_redirect _ _ _ _ _ _ _ _ _ (guard_history caught f x unlinked log)).
      intros σ r t.
      exact (invoking_local api catch_table caught names xs fn arg f x _ r t Hf Hx). }
    rewrite -(Nat.max_0_r (guard_slots f)).
    apply (history_chain syms _ _ _ _ _ _ _ _ _ Htarget).
    rewrite /first_decision /call_answer /call_after. case_bool_decide; last done.
    apply history_overlay_decision. intros r u.
    unfold decide_catch. cbn [catch_model exception_classes test_class invalid_target].
    destruct (check_pattern _ _ _ x) as [classes|]; cbn [fst snd].
    - split; [by intros [_ [-> ->]]|intros [-> ->]; by split].
    - split; first by intros [_ (e & [-> ->] & ->)].
      intros [-> ->]. split; first done. by exists 16.
  Qed.

  Lemma method_return_for names s xs fn arg f x w log :
    fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
    fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    hist (evaluate_statement api (catch_context ptr syms) catch_table s names
      (return_argument fn arg) xs) (w,log) (guard_slots f) (xs,call_answer s f x)
      (call_after s f w,guard_log f x log).
  Proof.
    intros Hf Hx. exact (@history_return_call string String.string_dec (link_world * list nat)%type
      unit nat _ _ syms api (catch_context ptr syms) catch_table s names fn arg xs f x
      _ _ _ _ Hf Hx (guard_history s f x w log)).
  Qed.

  Lemma guard_test_history xs fn arg f x log :
    fetch fn (locals xs) = Some (ObjectValue f) ->
    fetch arg (locals xs) = Some (ObjectValue x) ->
    hist (test catch_names fn arg xs) (unlinked,log) (guard_slots f) (first_decision f x).1
      ((first_decision f x).2,guard_log f x log).
  Proof. apply guard_history_for. Qed.
End Calls.
