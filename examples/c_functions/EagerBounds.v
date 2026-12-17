From Stdlib Require Import PeanoNat.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Interop
  NativeExamples Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct PrivateExample FrameControl
  StackProgram ParticipantSum MemberRuns TailService GetattrService GetattrRuns
  GetterHeap GetterModel GetterProgram DoubleRead DoubleReadPlan
  EagerProgram EagerPaths EagerSchedule.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  TraceBounds TracedBounds GetterHistory EagerMethods EagerHistory.

Local Open Scope nat_scope.

Section History.
  Variable kind : Eager.failure.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (EagerC.stack kind ptr syms).
  Local Notation m := (EagerC.semantics kind ptr syms).
  Local Notation invoke := (call m).
  Local Notation host := (EagerC.host kind).
  Local Notation native := (EagerC.native ptr syms).
  Local Notation member := (EagerC.frame_member kind).
  Local Notation pair_member := (EagerC.pair_member kind ptr syms).
  Local Notation bound := (traced syms).

  Lemma generated_rejection f args w log :
    Eager.dispatch f args w = OtherEntry ->
    trace_bound syms (invoke f args) (w,log) 0 (Raised 7) (w,log).
  Proof.
    intros Hsel. apply trace_local. intros σ r [[u next] τ].
    rewrite (call_selected m f args ((w,log),σ) OtherEntry Hsel)
      (unavailable_run EagerC.choose host ptr (method_entry ptr syms)
        (method_import ptr syms log_hold) EagerC.reject).
    change ((((r = Raised 7 ∧ u = w) ∧ next = log) ∧ τ = σ) <->
      r = Raised 7 ∧ ((u,next),τ) = ((w,log),σ)). naive_solver.
  Qed.

  Lemma generated_maker make x :
    bound (invoke make [x;6]) (Schedule.make_call kind make x).
  Proof.
    intros w log. have Hsel := Schedule.pair_route make x 6 w.
    unfold Schedule.make_call.
    destruct (Nat.eqb make 10) eqn:H10.
    { apply Nat.eqb_eq in H10. subst make. exact (generated_pair kind ptr syms x 6 w log). }
    destruct (Nat.eqb make 3) eqn:H3.
    { apply Nat.eqb_eq in H3. subst make. exact (generated_find kind ptr syms x 6 w log). }
    destruct (Nat.eqb make 22) eqn:H22; exists []; split; try done.
    - apply Nat.eqb_eq in H22. subst make. apply trace_local. intros σ.
      by apply (eager_pick (EagerC.lifted kind) _ member EagerC.choose native).
    - by apply generated_rejection.
  Qed.

  Lemma generated_outer read x n d :
    bound (invoke read [x;n;d]) (Schedule.outer_call kind read x n d).
  Proof.
    intros w log. have Hsel := Schedule.triple_route read x n d w.
    unfold Schedule.outer_call.
    destruct (Nat.eqb read 10) eqn:H10.
    { apply Nat.eqb_eq in H10. subst read. exact (generated_optional kind ptr syms x n d w log). }
    destruct (Nat.eqb read 4) eqn:H4.
    { apply Nat.eqb_eq in H4. subst read. exact (generated_getter kind ptr syms x n d w log). }
    exists []. split; first done.
    destruct (Nat.eqb read 3) eqn:H3.
    - apply Nat.eqb_eq in H3. subst read. apply trace_local. intros σ.
      exact (selected_tail EagerC.plan p pair_member tt 3 [x;n;d] ((w,log),σ) eq_refl).
    - by apply generated_rejection.
  Qed.

  (* Reading through a rebound outer callable can run a second C
     method. Its scratch slots are disjoint in time from the first. *)
  Theorem complete_eager read x n make :
    bound (invoke 24 [read;x;n;make]) (Schedule.run kind read x n make).
  Proof.
    apply (traced_redirect _ _ (eager_action invoke read x n make)).
    - intros v. by apply (eager_requests (EagerC.lifted kind) _ member EagerC.choose native).
    - unfold Schedule.run, eager_action.
      apply traced_bind; [apply generated_maker|intros; apply generated_outer].
  Qed.
End History.
