From Stdlib Require Import PeanoNat.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Interop
  NativeExamples Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression FrameControl StackProgram ParticipantSum
  TailService GetterHeap GetterModel GetterProgram GetterOutcome DoubleRead DoubleReadPaths
  DoubleReadPlan DoubleReadProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  TraceBounds ProgramBounds GetterHistory DoubleReadHistory.

Local Open Scope nat_scope.
Import Reads.
Local Notation world := ((access_state * list nat) * state)%type.

(* This model permits one transition from installed to replaced.
   A successful getter performs the only native call. The changed
   class and private log survive a later error in the picker. *)
Definition read_progress (w u : access_state) := u = w ∨ u = Replaced.
Definition read_slots w u := match u with Replaced => getter_frames w | _ => 0 end.
Definition record_read w u log := match u with Replaced => getter_log w log | _ => log end.

Lemma read_later w v u : read_progress w v -> read_progress v u -> read_progress w u.
Proof. unfold read_progress. naive_solver. Qed.

Lemma reuse_slots w v u : read_progress w v -> read_progress v u ->
  read_slots w u = Nat.max (read_slots w v) (read_slots v u).
Proof. intros [-> | ->] [-> | ->]; by destruct w as [[|]|]. Qed.

Lemma record_twice w v u : read_progress w v -> read_progress v u ->
  ∀ log, record_read w u log = record_read v u (record_read w v log).
Proof. intros [-> | ->] [-> | ->]; by destruct w as [[|]|]. Qed.

Section History.
  Variable first : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation choose := (method_select (Aux:=list nat) dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation frames := (frame_participant lifted (bodies first)).
  Local Notation plan := (λ v : world, access_plan (erase v)).
  Local Notation requests := (tail_service plan).
  Local Notation combined := (participant_sum frames requests).
  Local Notation native := (methods ptr syms log_hold fail).
  Local Notation p := (compiled_reads first ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation invoke := (call m).
  Local Notation member := (nested_member (right_member frames requests)
    (python_member choose combined native)).
  Local Notation bound := (program_bound syms read_progress read_slots record_read).

  Lemma unchanged_trace (act : effect world nat nat) w r :
    (∀ log σ, effect_at act ((w,log),σ) r ((w,log),σ)) ->
    read_progress w w ∧ ∀ log,
      trace_bound syms act (w,log) (read_slots w w) r (w,record_read w w log).
  Proof.
    intros H. split; first by left. intros log.
    by destruct w as [[|]|]; apply trace_local, H.
  Qed.

  Lemma pair_history f x n :
    bound (invoke f [x;n]) (ReadProgram.pair first f x n).
  Proof.
    intros w. unfold ReadProgram.pair.
    have Hsel := read_dispatch_pair f x n w.
    destruct (Nat.eqb f 3) eqn:Hf.
    - apply Nat.eqb_eq in Hf. subst f.
      destruct (access_plan w tt [x;n]) as [r|g xs] eqn:Hplan.
      + apply unchanged_trace. intros log σ out t.
        eapply iff_trans; first exact (selected_tail plan p member tt 3 [x;n] ((w,log),σ)
          eq_refl out t).
        rewrite /erase. cbn [fst]. by rewrite Hplan.
      + apply accessor_forward in Hplan as [-> [-> _]].
        split; first by right. intros log. destruct w as [[|]|].
        * apply trace_local. intros σ. exact (compiled_read first ptr syms (Installed true) log σ).
        * apply (trace_redirect _ _ (invoke 8 [14]) _ (Replaced,log)).
          -- intros σ. exact (compiled_read first ptr syms (Installed false) log σ).
          -- split; [apply compiled_hold|discriminate].
        * apply trace_local. intros σ. exact (compiled_read first ptr syms Replaced log σ).
    - destruct (Nat.eqb f 22) eqn:Hp.
      + apply Nat.eqb_eq in Hp. subst f. apply unchanged_trace. intros. apply compiled_pick.
      + apply unchanged_trace. intros log σ r [[u next] τ].
        rewrite (call_selected m f [x;n] ((w,log),σ) OtherEntry Hsel)
          (unavailable_run choose combined ptr (method_entry ptr syms)
            (method_import ptr syms log_hold) fail).
        change ((((r = Raised 7 ∧ u = w) ∧ next = log) ∧ τ = σ) <->
          r = Raised 7 ∧ ((u,next),τ) = ((w,log),σ)). naive_solver.
  Qed.

  Theorem complete_history picker read x :
    bound (invoke 24 [picker;read;x]) (ReadProgram.both first picker read x).
  Proof.
    apply (program_redirect _ _ _ _ _ (read_requests invoke picker read x)).
    - intros v r t. by apply (two_read_path first lifted _
        (left_member frames requests) choose native).
    - unfold read_requests, ReadProgram.both.
      apply (program_chain _ _ _ _ read_later reuse_slots record_twice); first apply pair_history.
      intros a. apply (program_chain _ _ _ _ read_later reuse_slots record_twice);
        [apply pair_history|intros; apply pair_history].
  Qed.
End History.
