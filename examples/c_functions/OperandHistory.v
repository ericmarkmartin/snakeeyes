From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameSteps StackProgram
  PrivateExample FlowControl ParticipantSum MemberRuns TailService
  GetterHeap GetterModel GetterProgram GetterOutcome OperandProgram OperandPath
  OperandOutcome OperandPrefix StackPrefix.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  RetryBounds SequenceBounds FlowTailCallbacks GetterHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

Definition use_log (abort : bool) (log : list nat) := if abort then log else 13::log.
Definition use_capacity (abort : bool) := if abort then 0 else 1.
Definition operand_log abort w log :=
  match w with
  | Installed true => log
  | _ => use_log abort (getter_log w log)
  end.
Definition operand_capacity abort w :=
  match w with
  | Installed true => 0
  | _ => Nat.max (getter_frames w) (use_capacity abort)
  end.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation choose := (method_select (Aux:=list nat) operand_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation frames := (flow_participant lifted no_bits operand_bodies).
  Local Notation plan := (λ v : world, access_plan (erase v)).
  Local Notation requests := (tail_service plan).
  Local Notation host := (participant_sum frames requests).
  Local Notation native := (methods ptr syms log_hold fail).
  Definition compiled_operands := generated_host operand_dispatch access_api no_bits
    operand_bodies access_plan 7 ptr syms (log_hold (W:=access_state) (Id:=nat)).
  Local Notation p := compiled_operands.
  Local Notation m := (stack_semantics p).
  Local Notation calls := (call m).
  Local Notation member := (nested_member (right_member frames requests)
    (python_member choose host native)).

  (* The tail service sends the getter a real loan of the descriptor
     which the global lookup subsequently unlinks. The C callee then
     receives that identity in the changed world. *)
  Lemma operand_prefix w (log : list nat) σ r t :
    calls 3 [2;6] ((w,log),σ) r t <->
    match w with
    | Installed false => calls 8 [14] ((Replaced,log),σ) r t
    | Installed true => r = Raised 7 ∧ t = ((Replaced,log),σ)
    | Replaced => r = Returned 13 ∧ t = ((Replaced,log),σ)
    end.
  Proof.
    have H := selected_tail plan p member tt 3 [2;6] ((w,log),σ) eq_refl r t.
    eapply iff_trans; first exact H. destruct w as [abort|]; last done.
    eapply iff_trans; first exact (operand_getter_path choose lifted plan native 14 2 1
      ((Installed abort,log),σ) (access_answer 8 (Installed abort)) ((Replaced,log),σ)
      eq_refl (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (access_target_at (Installed abort)))) r t).
    by destruct abort.
  Qed.

  Lemma operand_get_bound w log :
    call_bound syms (calls 3 [2;6]) (w,log) (getter_frames w)
      (read_outcome false w) (Replaced,getter_log w log).
  Proof.
    destruct w as [[|]|].
    - apply bound_local. intros σ. apply operand_prefix.
    - apply (bound_redirect _ _ (calls 8 [14]) _ (Replaced,log)).
      + intros σ. apply operand_prefix.
      + by apply (bound_echo choose host ptr syms log_hold fail).
    - apply bound_local. intros σ. apply operand_prefix.
  Qed.

  Lemma second_bound abort log :
    call_bound syms (chain (calls 3 [2;6]) (λ x, calls (operand_user abort) [x]))
      (Replaced,log) (use_capacity abort) (if abort then Raised 7 else Returned 13)
      (Replaced,use_log abort log).
  Proof.
    eapply bound_continue with (n:=0) (x:=13) (mid:=(Replaced,log)) (k:=use_capacity abort).
    - exact (operand_get_bound Replaced log).
    - destruct abort; last by apply (bound_echo choose host ptr syms log_hold fail).
      apply bound_local. intros σ r [[u next] τ].
      rewrite (call_selected m 11 [13] ((Replaced,log),σ) OtherEntry eq_refl)
        (unavailable_run choose host ptr (method_entry ptr syms)
          (method_import ptr syms log_hold) fail).
      change ((((r = Raised 7 ∧ u = Replaced) ∧ next = log) ∧ τ = σ) <->
        r = Raised 7 ∧ ((u,next),τ) = ((Replaced,log),σ)). naive_solver.
  Qed.

  Lemma remaining_bound abort x log :
    call_bound syms (chain (chain (calls 3 [2;6]) (λ v, calls (operand_user abort) [v]))
      (λ y, calls 22 [x;y])) (Replaced,log) (use_capacity abort)
      (if abort then Raised 7 else Returned x) (Replaced,use_log abort log).
  Proof.
    destruct abort.
    - apply bound_stop. exact (second_bound true log).
    - eapply bound_continue with (n:=1) (x:=13) (mid:=(Replaced,13::log)) (k:=0).
      + exact (second_bound false log).
      + apply bound_local. intros σ. exact (pick_path choose lifted plan native
          x 13 ((Replaced,13::log),σ) true eq_refl).
  Qed.

  (* The getter and use execute the same C body on distinct values.
     The final Python call selects its body after both increments. *)
  Theorem operand_history abort w log :
    call_bound syms (calls 10 (sample_args abort)) (w,log) (operand_capacity abort w)
      (sample_result abort w) (Replaced,operand_log abort w log).
  Proof.
    apply (bound_redirect _ _ (sample_operation calls 22 2 (operand_user abort)) _ (w,log)).
    - intros σ. exact (sample_path choose lifted plan native 22 2 (operand_user abort)
        ((w,log),σ) eq_refl).
    - unfold sample_operation. destruct w as [[|]|].
      + destruct abort; apply bound_stop; exact (operand_get_bound (Installed true) log).
      + eapply bound_continue with (n:=1) (x:=14) (mid:=(Replaced,14::log)) (k:=use_capacity abort).
        * exact (operand_get_bound (Installed false) log).
        * exact (remaining_bound abort 14 (14::log)).
      + eapply bound_continue with (n:=0) (x:=13) (mid:=(Replaced,log)) (k:=use_capacity abort).
        * exact (operand_get_bound Replaced log).
        * exact (remaining_bound abort 13 log).
  Qed.

  Local Notation pause use :=
    ([inl (inl (sample_pause use,operand_code Sample))]).
  Definition compiled_pause abort log σ :=
    let use := operand_user abort in
    let result := if abort then Raised 7 else Returned 13 in
    ∃ τ μ, preserved σ τ ∧ preserved τ μ ∧
      stack_prefix p (Dispatching 10 (sample_args abort) []) (((Installed false,log),σ),None)
        (Dispatching use [13] (pause use)) (((Replaced,14::log),τ),None) ∧
      stack_prefix p (Dispatching use [13] (pause use)) (((Replaced,14::log),τ),None)
        (Returning result (pause use)) (((Replaced,use_log abort (14::log)),μ),pending result).

  (* Both sides of the nested call have the very same saved operands.
     Its failure branch sets the pending indicator without resuming
     the caller or publishing a result. *)
  Theorem compiled_pause_reached abort log σ :
    linked syms σ -> capacity σ 1 -> compiled_pause abort log σ.
  Proof.
    intros Hlink Hcap.
    destruct (proj2 (operand_get_bound (Installed false) log σ Hlink) Hcap)
      as (τ & Hfirst & Hp).
    have Hnext : capacity τ (use_capacity abort).
    { apply (capacity_after _ _ _ Hp). eapply capacity_down; [|exact Hcap]. destruct abort; cbn; lia. }
    have Hsecond : effect_at (calls 3 [2;6]) ((Replaced,14::log),τ)
      (Returned 13) ((Replaced,14::log),τ) by exact (operand_prefix Replaced (14::log) τ).
    destruct (proj2 (second_bound abort (14::log) τ (preserved_link _ _ _ Hlink Hp)) Hnext)
      as (μ & Hrun & Hq).
    apply (chain_at _ _ _ _ _ Hsecond) in Hrun.
    exists τ,μ. split; first done. split; first done. split.
    - exact (reach_operand choose lifted plan native (operand_user abort)
        ((Installed false,log),σ) ((Replaced,14::log),τ) ((Replaced,14::log),τ)
        Hfirst (proj2 (Hsecond _ _) (conj eq_refl eq_refl)) [] eq_refl).
    - by apply prefix_returns.
  Qed.
End History.
