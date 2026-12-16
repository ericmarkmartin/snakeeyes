From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager ExceptionStack
  Interop CallExecution.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import ManagerTrace ManagerSimple ManagerStack ManagerProjection
  GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps ManagerMethodEffects ManagerOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection ServiceCallbacks
  ManagerCallbacks ManagerClient ManagerBounds ManagerRetains.

Local Open Scope nat_scope.

Definition cleanup_answer c (reason reply : api_result nat nat) :=
  match reason, reply with
  | _, Raised err => Raised err
  | Returned a, Returned _ => Returned (Completed a)
  | Raised e, Returned v => resolve_exception e (exit_test c v)
  end.

Section Reduction.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation model := (stack_context p outer_scope (compiled_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation program := (with_context model body 2).

  Lemma manager_captured w log σ :
    effect_at (capture model 2) ((w,log),σ) (Returned (3,bound_exit w)) ((w,log),σ).
  Proof.
    have Hd : no_binding_needed (compiled_config c).
    { apply overlay_direct. exact direct_special. }
    have Hbind := direct_binding_exact (compiled_config c) p outer_scope Hd.
    eapply (capture_at model 2 _ _ _ ((w,log),σ) ((w,log),σ)).
    - intros r u. by rewrite Hbind.
    - intros r u. by rewrite Hbind.
    - done.
  Qed.

  Lemma manager_setup_fails log σ :
    effect_at program ((Installed true,log),σ) (Raised 11) ((Replaced,log),σ).
  Proof.
    apply setup_error_at. eapply (enter_error_at model 2 3 5 _ ((Installed true,log),σ)
      11 ((Replaced,log),σ)).
    - exact (manager_captured (Installed true) log σ).
    - exact (compiled_entry ptr syms c outer_scope (Installed true) log σ).
    - done.
  Qed.

  (* No additional commit or native transition occurs between
     successful entry and the block, or between the block and exit. *)
  Lemma manager_opened w log σ :
    entry_reply w = Returned 2 ->
    ∀ out t, program ((w,log),σ) out t <->
      then_history (body 2) (leave_context model (bound_exit w)) ((Replaced,log),σ) out t.
  Proof.
    intros Hok out t. have Henter := compiled_entry ptr syms c outer_scope w log σ.
    rewrite Hok in Henter.
    have Hentry := enter_success_at model 2 3 (bound_exit w) _ _ _ _
      (manager_captured w log σ) Henter.
    split.
    - intros Hrun. destruct Hrun as [e v Hsetup|g y v reason mid r u Hsetup Hb Hleave].
      + apply Hentry in Hsetup. naive_solver.
      + apply Hentry in Hsetup as [[= -> ->] ->]. by exists reason,mid.
    - intros (reason & mid & Hb & Hleave).
      eapply (RunBody _ _ _ _ (bound_exit w) 2 ((Replaced,log),σ) reason mid);
        [by apply Hentry|done|done].
  Qed.

  Lemma manager_cleanup saved (reason : api_result nat nat) reply v :
    effect_at (λ v0, finish_exit model saved reason reply v0) v
      (cleanup_answer c reason reply) v.
  Proof.
    intros out t.
    destruct reason as [a|e],reply as [obj|err]; cbn [cleanup_answer finish_exit
      drop_temporary finish_handling stack_context].
    - naive_solver.
    - done.
    - destruct v as [[w log] σ], t as [[u hist] τ]. split.
      + intros (b & [[z xs] ρ] & [[-> Hz] [Hlog Hmem]] & -> & Hsame).
        cbn [fst snd erase] in Hz,Hlog,Hmem. subst z xs ρ. by inversion Hsame.
      + intros [-> ->]. exists (exit_test c obj),((w,log),σ). done.
    - done.
  Qed.
End Reduction.
