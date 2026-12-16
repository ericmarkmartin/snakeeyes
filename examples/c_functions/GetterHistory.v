From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameSteps StackProgram
  PrivateExample FlowControl ParticipantSum MemberRuns TailService
  GetterHeap GetterModel GetterProgram GetterPath GetterOutcome.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  SequenceBounds FlowTailCallbacks.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

Definition log_hold {W Id} (x : Id) (v : W * list Id) := (v.1,x :: v.2).
Definition calls_getter_echo w := match w with Installed false => true | _ => false end.
Definition getter_log w (log : list nat) := if calls_getter_echo w then 14 :: log else log.
Definition getter_frames w := if calls_getter_echo w then 1 else 0.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation choose := (method_select (Aux:=list nat) access_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation frames := (flow_participant lifted no_bits access_bodies).
  Local Notation plan := (λ v : world, access_plan (erase v)).
  Local Notation requests := (tail_service plan).
  Local Notation host := (participant_sum frames requests).
  Local Notation native := (methods ptr syms log_hold fail).
  Definition compiled_access := generated_host access_dispatch access_api no_bits
    access_bodies access_plan 7 ptr syms (log_hold (W:=access_state) (Id:=nat)).
  Local Notation p := compiled_access.
  Local Notation m := (stack_semantics p).
  Local Notation calls := (call m).
  Local Notation member := (nested_member (right_member frames requests)
    (python_member choose host native)).

  (* The tail service sends the getter a real loan of the descriptor
     which the global lookup subsequently unlinks. The C callee then
     receives that identity in the changed world. *)
  Lemma getter_prefix w (log : list nat) σ r t :
    calls 3 [2;6] ((w,log),σ) r t <->
    match w with
    | Installed false => calls 8 [14] ((Replaced,log),σ) r t
    | Installed true => r = Raised 7 ∧ t = ((Replaced,log),σ)
    | Replaced => r = Returned 13 ∧ t = ((Replaced,log),σ)
    end.
  Proof.
    have H := selected_tail plan p member tt 3 [2;6] ((w,log),σ) eq_refl r t.
    eapply iff_trans; first exact H. destruct w as [abort|]; last done.
    eapply iff_trans; first exact (getter_invoked choose lifted plan native 14 2 1
      ((Installed abort,log),σ) (access_answer 8 (Installed abort)) ((Replaced,log),σ)
      eq_refl (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (access_target_at (Installed abort)))) r t).
    by destruct abort.
  Qed.

  Lemma getter_bound w log :
    call_bound syms (calls 3 [2;6]) (w,log) (getter_frames w)
      (read_outcome false w) (Replaced,getter_log w log).
  Proof.
    destruct w as [[|]|].
    - apply bound_local. intros σ. apply getter_prefix.
    - apply (bound_redirect _ _ (calls 8 [14]) _ (Replaced,log)).
      + intros σ. apply getter_prefix.
      + by apply (bound_echo choose host ptr syms log_hold fail).
    - apply bound_local. intros σ. apply getter_prefix.
  Qed.

  (* The first call may return an alias of its own getter argument.
     The second call sees the edited class. It cannot enter C again. *)
  Theorem getter_history again w log :
    call_bound syms (calls (reader again) [2]) (w,log) (getter_frames w)
      (read_outcome again w) (Replaced,getter_log w log).
  Proof.
    destruct again.
    - apply (bound_redirect _ _
        (chain (calls 3 [2;6]) (λ _, calls 3 [2;6])) _ (w,log)).
      + intros σ. by apply (repeated_invoked choose lifted plan native).
      + destruct w as [[|]|].
        * apply bound_stop. exact (getter_bound (Installed true) log).
        * apply (bound_continue _ _ _ _ 1 14 (Replaced,14 :: log) 0).
          -- exact (getter_bound (Installed false) log).
          -- exact (getter_bound Replaced (14 :: log)).
        * apply (bound_continue _ _ _ _ 0 13 (Replaced,log) 0); exact (getter_bound Replaced log).
    - apply (bound_redirect _ _ (calls 3 [2;6]) _ (w,log)); last apply getter_bound.
      intros σ. by apply (read_invoked choose lifted plan native).
  Qed.

  Lemma getter_untouched again w log σ :
    calls_getter_echo w = false ->
    effect_at (calls (reader again) [2]) ((w,log),σ)
      (read_outcome again w) ((Replaced,log),σ).
  Proof.
    intros H.
    have Hfirst : effect_at (calls 3 [2;6]) ((w,log),σ)
        (read_outcome false w) ((Replaced,log),σ).
    { intros r t. rewrite getter_prefix. by destruct w as [[|]|]. }
    intros r t. destruct again.
    - eapply iff_trans; first exact (repeated_invoked choose lifted plan native 2
        ((w,log),σ) eq_refl r t).
      destruct w as [[|]|]; [by eapply chain_error_at|done|].
      eapply chain_success_at; exact Hfirst.
    - eapply iff_trans; first exact (read_invoked choose lifted plan native 2
        ((w,log),σ) eq_refl r t). apply Hfirst.
  Qed.
End History.
