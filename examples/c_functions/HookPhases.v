From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import StackProgram GetterHeap GetterProgram GetterPath
  HookStackGraph HookStackModel HookStackProgram HookStackPath HookStackOutcome HookFollow DispatchFollow.
From SnakeEyes.CAPI Require Import NativeMachine NativeCapacity NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  TraceBounds GetterHistory HookCallbacks HookHistory.

Local Open Scope nat_scope.

Definition first_selected {Id E} (out : option Id * api_result Id E) :=
  match out.1 with Some y => Returned y | None => out.2 end.
Definition query_mid c accept abort :=
  match c with TryMissing => (Installed abort,1) | _ => query_state c accept abort end.

Section Phases.
  Variable accept : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (hook_lift (list nat)).
  Local Notation choose := (method_select (Aux:=list nat) hook_dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=hook_state) 31)).
  Local Notation native := (methods ptr syms log_hold fail).
  Local Notation host := (hook_host (list nat) accept).
  Local Notation plan := (hook_plan (Aux:=list nat)).
  Local Notation capture := (hook_capture (Aux:=list nat)).
  Local Notation release := (hook_cleanup (Aux:=list nat)).
  Local Notation matches := (catches_hook accept).
  Local Notation frame := (caller_slot lifted plan capture matches release).
  Local Notation direct := (plain_through lifted plan capture matches release choose native).
  Local Notation calls := (call (stack_semantics (compiled_hooks accept ptr syms log_hold))).
  Local Notation issued n := (calls 22 [2;n]).

  Lemma query_field_history w log :
    trace_bound syms (issued 6) (w,log) (room (field_kept accept w))
      (first_reply accept w) (field_after accept w,observed (field_kept accept w) log).
  Proof.
    apply (trace_redirect _ _ (calls 3 [2;6]) _ (w,log)).
    - intros σ. by apply (variable_through choose lifted host frame native).
    - apply field_history.
  Qed.

  Lemma bad_descriptor_history w log :
    trace_bound syms (issued 14) (w,log) 0 (Raised 31) (w,log).
  Proof.
    apply (trace_redirect _ _ (calls 3 [2;14]) _ (w,log)).
    - intros σ. by apply (variable_through choose lifted host frame native).
    - apply (bypass_history accept ptr syms w 14 log None); first by intros e [= <-]; destruct accept.
      apply trace_local. intros σ r t.
      eapply iff_trans; first exact (direct 26 [2;14] ((w,log),σ) eq_refl r t). done.
  Qed.

  (* The recorded increment, when present, is on precisely the object
     exported as the saved first result. The second read may fail. *)
  Theorem first_phase c abort log :
    let out := query_out c accept abort in
    trace_bound syms (issued (query_input c)) ((Installed abort,0),log) (room out.1)
      (first_selected out) (query_mid c accept abort,observed out.1 log).
  Proof.
    destruct c.
    - have H := query_field_history (Installed abort,0) log.
      by destruct abort, accept.
    - exact (absent_history accept ptr syms (Installed abort,0) log).
    - exact (alias_history accept ptr syms (Installed abort,0) log).
  Qed.

  Theorem next_phase c abort log :
    let mid := query_mid c accept abort in
    let after := query_state c accept abort in
    match query_out c accept abort with
    | (Some y,r) => ∀ σ, effect_at (issued y) ((mid,log),σ) r ((after,log),σ)
    | (None,Raised _) => mid = after
    | (None,Returned _) => False
    end.
  Proof.
    destruct c.
    - destruct abort.
      + have H := proj2 (query_field_history (Replaced,1) log) eq_refl.
        by destruct accept.
      + exact (proj2 (bad_descriptor_history (Replaced,0) log) eq_refl).
    - exact (proj2 (absent_history accept ptr syms (Installed abort,1) log) eq_refl).
    - done.
  Qed.
End Phases.

Section Composition.
  Context {W Id : Type}.
  Variable syms : symbols.
  Variable op : Id -> Id -> effect (W * state) Id Id.
  Variable x k : Id.
  Variable w mid u : W.
  Variable n : nat.
  Variable out : option Id * api_result Id Id.
  Hypothesis Hfirst : trace_bound syms (op x k) w n (first_selected out) mid.
  Hypothesis Hnext :
    match out with
    | (Some y,r) => ∀ σ, effect_at (op x y) (mid,σ) r (u,σ)
    | (None,Raised _) => mid = u
    | (None,Returned _) => False
    end.

  (* The second call returns all native memory unchanged, including
     the history produced by the first invocation. *)
  Theorem trace_saved σ :
    linked syms σ ->
    (∀ r v τ, use_action op x k (w,σ) r (v,τ) ->
      r = out ∧ v = u ∧ preserved σ τ ∧ (n = 0 -> τ = σ)) ∧
    (capacity σ n -> ∃ τ, use_action op x k (w,σ) out (u,τ) ∧ preserved σ τ).
  Proof.
    intros Hlink.
    destruct Hfirst as [Hb Hlocal]. destruct (Hb σ Hlink) as [Hall Hex].
    have Hsame r v τ : op x k (w,σ) r (v,τ) -> n = 0 -> τ = σ.
    { intros H Hz. by apply (Hlocal Hz σ) in H as [_ [= _ ->]]. }
    destruct out as [[y|] r].
    - cbn [first_selected fst] in Hall, Hex. split.
      + intros [[z|] q] v τ.
        * intros ([a μ] & Hstep & Hmore). have Hτ := Hsame _ _ _ Hstep.
          destruct (Hall _ _ _ Hstep) as [[= ->] [-> Hp]].
          apply Hnext in Hmore as [-> [= -> ->]]. done.
        * destruct q; first done. intros Hbad. by destruct (Hall _ _ _ Hbad) as [Hbad' _].
      + intros Hroom. destruct (Hex Hroom) as (τ & Hstep & Hp).
        exists τ. split; last done. exists (mid,τ). split; [done|by apply Hnext].
    - destruct r as [z|e]; first done. subst mid. cbn [first_selected fst snd] in Hall, Hex.
      split.
      + intros [[z|] q] v τ.
        * intros ([a μ] & Hbad & _). by destruct (Hall _ _ _ Hbad) as [Hbad' _].
        * destruct q; first done. intros Hstep. have Hτ := Hsame _ _ _ Hstep.
          destruct (Hall _ _ _ Hstep) as [[= ->] [-> Hp]]. done.
      + exact Hex.
  Qed.
End Composition.
