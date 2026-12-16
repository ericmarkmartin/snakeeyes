From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Condition Interop
  NativeExamples Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameSteps StackProgram
  PrivateExample FlowControl ConditionalTruth SavedGlobalModel SavedGlobalProgram
  LazyModel LazyBinding LazyOutcome LazyPath.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  RelayHistory FlowCallbacks SequenceBounds.

Local Open Scope nat_scope.

Definition invokes_echo (take bit : bool) w :=
  match w with PickAndRaise => false | _ => Bool.eqb take bit end.
Definition lazy_log take bit y w (log : list nat) := if invokes_echo take bit w then y :: log else log.
Definition lazy_frames take bit w := if invokes_echo take bit w then 1 else 0.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable take bit : bool.
  Local Notation world := ((binding_state * list nat) * state)%type.
  Local Notation lifted := (extended_api (Aux:=list nat) binding_api).
  Local Notation choose := (method_select (Aux:=list nat) lazy_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=binding_state) 7)).
  Local Notation host := (flow_participant lifted read_bit (lazy_bodies take bit)).
  Local Notation native := (methods ptr syms record_increment fail).
  Definition compiled_lazy := generated_flow lazy_dispatch binding_api read_bit
    (lazy_bodies take bit) 7 ptr syms record_increment.
  Local Notation m := (stack_semantics compiled_lazy).
  Local Notation calls := (call m).
  Local Notation truth := (λ x, extend_effect (S:=state) (extend_effect (S:=list nat) (lazy_truth bit x))).

  Lemma lazy_rejected f xs (v : world) :
    choose f xs v = OtherEntry -> effect_at (calls f xs) v (Raised 7) v.
  Proof.
    destruct v as [[w log] σ]. intros Hsel r [[u hist] τ].
    rewrite (call_selected m _ _ _ _ Hsel)
      (unavailable_run choose host ptr (method_entry ptr syms)
        (method_import ptr syms record_increment) fail).
    unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
  Qed.

  Lemma compiled_truth :
    supplies_truth (replace_calls lifted calls) truth read_bit lazy_outer_table 0.
  Proof.
    apply (supplies_trigger _ _ bit).
    - intros [[w log] σ]. exists w, ((EchoInstalled,log),σ). split.
      + exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (lazy_truth_at bit w))).
      + apply (switch_frame choose lifted native take bit); first done.
        exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (trigger_at w))).
    - intros x [[w log] σ] Hx. split.
      + have H : effect_at (lazy_truth bit x) w (Raised 7) w.
        { by rewrite /lazy_truth (proj2 (Nat.eqb_neq x 2) Hx). }
        exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log H)).
      + apply lazy_rejected. by destruct x as [|[|[|x]]].
  Qed.

  Lemma lazy_prefix y w (log : list nat) σ :
    ∀ r u, calls 10 [2;y] ((w,log),σ) r u <->
      chain (lazy_suffix calls take bit y w) (λ x, calls (selected_target w) [2;x])
        ((EchoInstalled,log),σ) r u.
  Proof.
    apply (lazy_invocation choose lifted native take bit truth compiled_truth y
      ((w,log),σ) w ((EchoInstalled,log),σ)); first done.
    - exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (target_at w))).
    - exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (lazy_truth_at bit w))).
    - intros _ _. exact (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (target_at EchoInstalled))).
  Qed.

  (* If the truth method raises or the second operand is skipped,
     not even a native activation record has touched memory. *)
  Lemma lazy_untouched y w log σ :
    invokes_echo take bit w = false ->
    effect_at (calls 10 [2;y]) ((w,log),σ) (selected_answer take bit y w) ((EchoInstalled,log),σ).
  Proof.
    intros Hskip r t. rewrite lazy_prefix. destruct w.
    - cbn [invokes_echo] in Hskip. rewrite /lazy_suffix /selected_answer /pick Hskip.
      eapply chain_success_at; first done. by apply (picker_frame choose lifted native take bit).
    - by eapply chain_error_at.
    - cbn [invokes_echo] in Hskip. rewrite /lazy_suffix Hskip.
      eapply chain_success_at; first done. by apply lazy_rejected.
  Qed.

  Theorem lazy_history y w log :
    call_bound syms (calls 10 [2;y]) (w,log) (lazy_frames take bit w)
      (selected_answer take bit y w) (EchoInstalled,lazy_log take bit y w log).
  Proof.
    unfold lazy_frames, lazy_log. destruct (invokes_echo take bit w) eqn:Hrun.
    - apply (bound_redirect _ _ (chain (lazy_suffix calls take bit y w)
        (λ x, calls (selected_target w) [2;x])) _ (EchoInstalled,log));
        first by intros σ; apply lazy_prefix.
      have Htake : Bool.eqb take bit = true by destruct w.
      have Hsuffix : lazy_suffix calls take bit y w = calls 8 [y].
      { by destruct w; try done; rewrite /lazy_suffix Htake. }
      rewrite Hsuffix. apply (bound_continue _ _ _ _ 1 y (EchoInstalled,y :: log) 0).
      + by apply (bound_echo choose host ptr syms record_increment fail).
      + apply bound_local. intros σ. destruct w.
        * rewrite /selected_answer /pick Htake. by apply (picker_frame choose lifted native take bit).
        * done.
        * by apply lazy_rejected.
    - apply bound_local. intros σ. by apply lazy_untouched.
  Qed.
End History.
