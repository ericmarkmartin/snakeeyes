From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameSteps StackProgram
  PrivateExample FlowControl ParticipantSum MemberRuns TailService FallbackControl RetryProjection
  GetterHeap GetterModel GetterProgram GetterPath GetterOutcome HookStackGraph HookStackModel
  HookStackProgram HookStackPath HookStackOutcome.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  TraceBounds GetterHistory HookCallbacks.

Local Open Scope nat_scope.
Local Notation world := (hook_memory (list nat)).
Local Notation lifted := (hook_lift (list nat)).
Local Notation choose := (method_select (Aux:=list nat) hook_dispatch).
Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=hook_state) 31)).
Local Notation plan := (hook_plan (Aux:=list nat)).
Local Notation select_pair := (hook_capture (Aux:=list nat)).
Local Notation release := (hook_cleanup (Aux:=list nat)).

(* A single top-level read can reach Echo on the descriptor itself
   or on the name. The two paths are mutually exclusive. *)
Definition observed (v : option nat) (log : list nat) :=
  match v with Some x => x :: log | None => log end.
Definition room (v : option nat) := match v with Some _ => 1 | None => 0 end.
Definition backup_kept w (n : nat) := if Nat.eqb (saved_hook w) 27 then Some n else None.
Definition field_kept (accept : bool) (w : hook_state) :=
  match w.1 with
  | Installed false => Some 14
  | Installed true => if accept then backup_kept w 6 else None
  | Replaced => None
  end.

Section Calls.
  Variable accept : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation matches := (catches_hook accept).
  Local Notation host := (hook_host (list nat) accept).
  Local Notation native := (methods ptr syms log_hold fail).
  Local Notation p := (compiled_hooks accept ptr syms log_hold).
  Local Notation calls := (call (stack_semantics p)).
  Local Notation direct := (plain_through lifted plan select_pair matches release choose native).
  Local Notation hooked := (hooks_through lifted plan select_pair matches release choose native).
  Local Notation frame := (caller_slot lifted plan select_pair matches release).
  Local Notation service := (fallback_action select_pair matches release calls tt).
  Local Notation trace act w log kept out u :=
    (trace_bound syms act (w,log%list) (room kept) out (u,observed kept log)).

  Lemma direct_field_prefix w (log : list nat) σ r t :
    calls 26 [2;6] ((w,log),σ) r t <->
    let next := ((after_hook_getter w,log),σ) in
    match w.1 with
    | Installed false => calls 8 [14] next r t
    | Installed true => r = Raised 7 ∧ t = next
    | Replaced => r = Returned 13 ∧ t = next
    end.
  Proof.
    eapply iff_trans; first exact (direct 26 [2;6] ((w,log),σ) eq_refl r t).
    destruct w as [[b|] k]; last done.
    eapply iff_trans; first exact (getter_through choose lifted host frame native 14 2 1
      ((Installed b,k,log),σ) _ _ eq_refl (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (hook_target_at (Installed b,k)))) r t).
    by destruct b.
  Qed.

  Lemma direct_missing_prefix w log σ :
    effect_at (calls 26 [2;12]) ((w,log),σ) (Raised 15) ((w,log),σ).
  Proof.
    intros r t. eapply iff_trans; first exact (direct 26 [2;12] ((w,log),σ) eq_refl r t).
    done.
  Qed.

  Lemma saved_history w n u log :
    trace (calls (saved_hook w) [2;n]) u log (backup_kept w n) (backup_reply w n) u.
  Proof.
    have Hold : trace (calls 27 [2;n]) u log (Some n) (Returned n) u.
    { apply (trace_redirect _ _ (calls 8 [n]) _ (u,log)).
      - intros σ. by apply (original_hook lifted plan select_pair matches release choose native).
      - split; last done. by apply (bound_echo choose host ptr syms log_hold fail). }
    have Hnew : trace (calls 29 [2;n]) u log None (Raised 15) u.
    { apply (trace_redirect _ _ (calls 26 [2;12]) _ (u,log)).
      - intros σ. by apply (replacement_hook lifted plan select_pair matches release choose native).
      - apply trace_local, direct_missing_prefix. }
    destruct w as [[b|] [|k]]; [exact Hold|exact Hnew|exact Hnew|exact Hnew].
  Qed.

  Lemma clear_private e mid (log : list nat) σ t :
    release e ((mid,log),σ) t <-> t = ((after_hook_clear mid,log),σ).
  Proof.
    destruct t as [[u saved] τ]. unfold hook_cleanup, extend_release, clear_hook.
    cbn [fst snd]. naive_solver.
  Qed.

  Lemma caught_history w n log e mid :
    (∀ σ, effect_at (calls 26 [2;n]) ((w,log),σ) (Raised e) ((mid,log),σ)) ->
    matches e = true ->
    trace (calls 3 [2;n]) w log (backup_kept w n) (backup_reply w n) (after_hook_clear mid).
  Proof.
    intros Hfirst Hmatch. apply (trace_redirect _ _ (service [2;n]) _ (w,log)).
    - intros σ. by apply (hooked 3 [2;n]).
    - eapply (trace_match _ select_pair matches release calls tt [2;n] 26 (saved_hook w)
        (w,log) (λ _, hook_targets n w) _ _ _ _ _ _ Hfirst Hmatch (clear_private e mid log)).
      apply saved_history.
  Qed.

  Lemma bypass_history w n log seen out u :
    (∀ e, out = Raised e -> matches e = false) ->
    trace (calls 26 [2;n]) w log seen out u ->
    trace (calls 3 [2;n]) w log seen out u.
  Proof.
    intros Hno Hprimary. apply (trace_redirect _ _ (service [2;n]) _ (w,log)).
    - intros σ. by apply (hooked 3 [2;n]).
    - exact (trace_no_match _ select_pair matches release calls tt [2;n] 26 (saved_hook w)
        (w,log) (λ _, hook_targets n w) _ _ _ Hno Hprimary).
  Qed.

  Theorem field_history w log :
    trace (calls 3 [2;6]) w log (field_kept accept w)
      (first_reply accept w) (field_after accept w).
  Proof.
    destruct w as [[[|]|] k].
    - have Hfail : ∀ σ, effect_at (calls 26 [2;6]) ((Installed true,k,log),σ)
          (Raised 7) ((Replaced,k,log),σ) by intros σ; exact (direct_field_prefix (Installed true,k) log σ).
      have Hcaught := caught_history (Installed true,k) 6 log 7 (Replaced,k) Hfail.
      have Hskip := bypass_history (Installed true,k) 6 log None (Raised 7) (Replaced,k).
      destruct accept.
      + by apply Hcaught.
      + apply Hskip; [by intros e [= <-]|by apply trace_local].
    - apply bypass_history; first done.
      apply (trace_redirect _ _ (calls 8 [14]) _ ((Replaced,k),log)).
      + intros σ. exact (direct_field_prefix (Installed false,k) log σ).
      + split; last done. by apply (bound_echo choose host ptr syms log_hold fail).
    - apply bypass_history; first done. apply trace_local. intros σ. exact (direct_field_prefix (Replaced,k) log σ).
  Qed.

  Theorem reader_history again w log :
    trace (calls (reader again) [2]) w log (field_kept accept w)
      (field_reply accept again w) (field_after accept w).
  Proof.
    destruct again.
    - apply (trace_redirect _ _ (chain (calls 3 [2;6]) (λ _, calls 3 [2;6])) _ (w,log)).
      + intros σ. by apply (repeated_through choose lifted host frame native).
      + apply (trace_next _ _ _ _ _ (first_reply accept w) _ 13); first apply field_history.
        intros σ.
        have Hafter k : effect_at (calls 3 [2;6])
            ((Replaced,k,observed (field_kept accept w) log),σ)
            (Returned 13) ((Replaced,k,observed (field_kept accept w) log),σ)
          by exact (proj2 (field_history (Replaced,k) _) eq_refl σ).
        unfold field_after, routed_after.
        destruct (matched_hook accept (read_outcome false w.1)); apply Hafter.
    - apply (trace_redirect _ _ (calls 3 [2;6]) _ (w,log)).
      + intros σ. by apply (read_through choose lifted host frame native).
      + have H := field_history w log. unfold field_reply. by destruct (first_reply accept w).
  Qed.

  Theorem absent_history w log :
    trace (calls 22 [2;12]) w log (backup_kept w 12) (backup_reply w 12) (after_hook_clear w).
  Proof.
    apply (trace_redirect _ _ (calls 3 [2;12]) _ (w,log)).
    - intros σ. by apply (variable_through choose lifted host frame native).
    - apply (caught_history w 12 log 15); [apply direct_missing_prefix|done].
  Qed.

  Theorem alias_history w log :
    trace (calls 22 [2;2]) w log None (Raised 31) w.
  Proof.
    apply (trace_redirect _ _ (calls 3 [2;2]) _ (w,log)).
    - intros σ. by apply (variable_through choose lifted host frame native).
    - apply bypass_history; first by intros e [= <-]; destruct accept.
      apply trace_local. intros σ r t.
      eapply iff_trans; first exact (direct 26 [2;2] ((w,log),σ) eq_refl r t).
      done.
  Qed.
End Calls.
