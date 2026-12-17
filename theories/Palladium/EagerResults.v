From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Interop
  CallExecution NativeExamples NativeStackRuns.
From SnakeEyes.Palladium Require Import TracedProgram TailService GetattrService GetattrRuns
  ExpressionFrame StackProgram ParticipantSum GetterHeap GetterModel GetterProgram
  DoubleRead DoubleReadPlan EagerProgram EagerPaths EagerDispatch EagerSchedule.

Import Eager.

Section Results.
  Variable kind : failure.
  Local Notation invoke := (calls kind).
  Local Notation frame_member := (left_member (frames kind) services).

  Lemma eager_echo x w : effect_at (invoke 8 [x]) w (Returned x) w.
  Proof.
    intros r t. rewrite /calls (call_selected (semantics kind) 8 [x] w (NativeEntry Echo) eq_refl).
    apply native_echo_run.
  Qed.

  Lemma eager_getter_result d x c :
    predicts (invoke 4 [d;x;c]) (Schedule.getter kind d).
  Proof.
    intros w log.
    have Hget := eager_getter (api kind) (host kind) frame_member
      dispatch access_native d x c w _ _ eq_refl (target_at kind w).
    destruct w as [[|]|]; intros r t.
    all: eapply iff_trans; first exact (Hget r t).
    - done.
    - apply eager_echo.
    - apply eager_echo.
  Qed.

  Lemma eager_find_result x n :
    predicts (invoke 3 [x;n]) (Schedule.find kind x n).
  Proof.
    intros w log. rewrite /Schedule.find. cbn [fst].
    have Hsvc := selected_tail access_plan (stack kind) (eager_pair_member kind)
      tt 3 [x;n] w eq_refl.
    destruct (access_plan w tt [x;n]) as [r|g args] eqn:Hplan.
    - exact Hsvc.
    - apply accessor_forward in Hplan as (_ & _ & -> & -> & _).
      have Hget := eager_getter_result 14 2 1 w log.
      destruct (Schedule.getter kind 14 (w,log)) as [out [u l]].
      intros y t. eapply iff_trans; first apply Hsvc. apply Hget.
  Qed.

  Lemma eager_pair_run x n w r t :
    invoke 10 [x;n] w r t <-> invoke 3 [x;n] w r t.
  Proof.
    rewrite eager_getattr. symmetry. apply (eager_pair kind x n w).
  Qed.

  Lemma eager_optional x n d :
    predicts (invoke 10 [x;n;d]) (Schedule.optional kind x n d).
  Proof.
    intros w log. have Hfind := eager_find_result x n w log.
    unfold Schedule.optional. destruct (Schedule.find kind x n (w,log)) as [out [u more]].
    intros r t. eapply iff_trans; first exact (selected_getattr _ _ _ _ _
      (eager_builtin_member kind) 10 [x;n;d] w eq_refl r t).
    split.
    - intros (answer & mid & Hcall & Hfinish). apply Hfind in Hcall as [-> ->].
      rewrite /AttrService.finish in Hfinish. rewrite /Schedule.complete.
      by destruct (AttrService.recover _ _ _) as [[v e]|].
    - intros H. exists out,u. split; first by apply Hfind.
      rewrite /AttrService.finish. rewrite /Schedule.complete in H.
      by destruct (AttrService.recover _ _ _) as [[v e]|].
  Qed.

  Lemma eager_make_at make x :
    predicts (invoke make [x;6]) (Schedule.make_call kind make x).
  Proof.
    intros w log. have Hsel := Schedule.pair_route make x 6 w.
    unfold Schedule.make_call.
    destruct (Nat.eqb make 10) eqn:H10.
    { apply Nat.eqb_eq in H10. subst make.
      exact (predict_if _ _ _ (eager_pair_run x 6) (eager_find_result x 6) w log). }
    destruct (Nat.eqb make 3) eqn:H3.
    { apply Nat.eqb_eq in H3. subst make. exact (eager_find_result x 6 w log). }
    destruct (Nat.eqb make 22) eqn:H22.
    - apply Nat.eqb_eq in H22. subst make.
      by apply (eager_pick (api kind) _ frame_member dispatch access_native).
    - intros r t. rewrite /calls (call_selected (semantics kind) _ _ _ _ Hsel).
      apply native_external_run.
  Qed.

  Lemma eager_outer_at read x n d :
    predicts (invoke read [x;n;d]) (Schedule.outer_call kind read x n d).
  Proof.
    intros w log. have Hsel := Schedule.triple_route read x n d w.
    unfold Schedule.outer_call.
    destruct (Nat.eqb read 10) eqn:H10.
    { apply Nat.eqb_eq in H10. subst read. exact (eager_optional x n d w log). }
    destruct (Nat.eqb read 4) eqn:H4.
    { apply Nat.eqb_eq in H4. subst read. exact (eager_getter_result x n d w log). }
    destruct (Nat.eqb read 3) eqn:H3.
    - apply Nat.eqb_eq in H3. subst read.
      exact (selected_tail access_plan (stack kind) (eager_pair_member kind)
        tt 3 [x;n;d] w eq_refl).
    - intros r t. rewrite /calls (call_selected (semantics kind) _ _ _ _ Hsel).
      apply native_external_run.
  Qed.

  Theorem eager_predicts read x n make :
    predicts (invoke 24 [read;x;n;make]) (Schedule.run kind read x n make).
  Proof.
    apply (predict_if _ _ _ (eager_summary kind read x n make)).
    apply predict_chain; [apply eager_make_at|intros; apply eager_outer_at].
  Qed.

  Theorem eager_result read x n make :
    implements (frame_execution (bodies Reads.Both) (eager_checked kind) [read;x;n;make])
      (Schedule.public kind read x n make).
  Proof.
    apply erase_prediction. apply (predict_if _ (invoke 24 [read;x;n;make])).
    - intros. symmetry. apply eager_guarded.
    - apply eager_predicts.
  Qed.
End Results.
