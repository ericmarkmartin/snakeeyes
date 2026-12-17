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
  TraceBounds TracedBounds GetterHistory EagerMethods.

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
  Local Notation builtin := (EagerC.builtin_member kind ptr syms).
  Local Notation pair_member := (EagerC.pair_member kind ptr syms).
  Local Notation bound := (traced syms).

  (* An unsuccessful lookup of the global target replaces the class
     before raising. Only the successful case enters C. *)
  Lemma generated_getter d x c :
    bound (invoke 4 [d;x;c]) (Schedule.getter kind d).
  Proof.
    intros w log.
    have Hpath σ := eager_getter (EagerC.lifted kind) host member EagerC.choose native
      d x c ((w,log),σ) (Eager.answer kind w) ((Replaced,log),σ) eq_refl
      (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (Eager.target_at kind w))).
    destruct w as [[|]|].
    { exists []. split; first done. apply trace_local. intros σ. exact (Hpath σ). }
    all: exists [d]; split; first done.
    all: apply (trace_redirect _ _ (invoke 8 [d]) _ (Replaced,log));
      [intros σ; exact (Hpath σ)|split; last discriminate].
    all: by apply (bound_echo EagerC.choose host ptr syms log_hold EagerC.reject).
  Qed.

  Lemma generated_find x n :
    bound (invoke 3 [x;n]) (Schedule.find kind x n).
  Proof.
    intros w log. rewrite /Schedule.find. cbn [fst].
    have Hsvc : ∀ σ r t, invoke 3 [x;n] ((w,log),σ) r t <->
        tail_action invoke (access_plan w tt [x;n]) ((w,log),σ) r t.
    { intros σ. exact (selected_tail EagerC.plan p pair_member tt 3 [x;n] ((w,log),σ) eq_refl). }
    destruct (access_plan w tt [x;n]) as [r|g args] eqn:Hplan.
    - exists []. split; first done. apply trace_local. exact Hsvc.
    - apply accessor_forward in Hplan as (_ & _ & -> & -> & _).
      have Hget := generated_getter 14 2 1 w log.
      destruct (Schedule.getter kind 14 (w,log)) as [out [u l]].
      destruct Hget as (added & Hlog & Hb). exists added. split; first done.
      apply (trace_redirect _ _ (invoke 4 [14;2;1]) _ (w,log)); [exact Hsvc|exact Hb].
  Qed.

  Lemma generated_pair x n :
    bound (invoke 10 [x;n]) (Schedule.find kind x n).
  Proof.
    eapply traced_redirect; last apply generated_find.
    intros v r t. rewrite (selected_getattr _ _ _ _ _ builtin 10 [x;n] v eq_refl).
    exact (AttrService.pair EagerC.reader Eager.missing EagerC.clear EagerC.arity invoke x n v r t).
  Qed.

  (* Matching clears this profile's pending error without further
     mutation. The tail includes the getter's log and heap effects,
     even when the final value is the caller's default. *)
  Lemma generated_optional x n d :
    bound (invoke 10 [x;n;d]) (Schedule.optional kind x n d).
  Proof.
    apply (traced_map syms _ (invoke 3 [x;n]) (Schedule.find kind x n) (Schedule.complete d)); last apply generated_find.
    intros v r t. rewrite (selected_getattr _ _ _ _ _ builtin 10 [x;n;d] v eq_refl).
    split.
    - intros (answer & mid & Hcall & Hfinish). exists answer.
      rewrite /AttrService.finish in Hfinish. rewrite /Schedule.complete.
      destruct (AttrService.recover _ _ _) as [[value e]|].
      + destruct Hfinish as [-> Hclear]. apply EagerC.clear_exact in Hclear as ->. done.
      + by destruct Hfinish as [-> ->].
    - intros (answer & Hcall & ->). exists answer,t. split; first exact Hcall.
      rewrite /AttrService.finish /Schedule.complete.
      destruct (AttrService.recover _ _ _) as [[value e]|]; last done.
      by rewrite EagerC.clear_exact.
  Qed.
End History.
