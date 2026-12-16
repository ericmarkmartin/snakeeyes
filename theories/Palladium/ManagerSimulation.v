From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager Attributes
  ExceptionStack Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import ManagerStack ManagerProjection.

(* Completed runs of a binding may grow private allocation records,
   including while a saved exit, a result or an exception is live.
   Only manager primitives are required to satisfy [steady]. *)
Section Simulation.
  Context {W V Slot F N C K F' N' C' K' : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable steady : V -> V -> Prop.
  Variable valid : V -> Prop.
  Variable stable : V -> V -> Prop.
  Variable config : manager_services W Id Slot.
  Variable p : handler_stack Id -> procedures W Id Id F N C K.
  Variable q : handler_stack Id -> procedures V Id Id F' N' C' K'.
  Variable s : handler_stack Id.
  Local Notation base := (stack_context p s config).
  Local Notation ext := (stack_context q s (overlay_manager view steady config)).
  Local Notation high t := (call (stack_semantics (p t))).
  Local Notation low t := (call (stack_semantics (q t))).
  Hypothesis Hrefl : ∀ v, stable v v.
  Hypothesis Htrans : ∀ v u t, stable v u -> stable u t -> stable v t.
  Hypothesis Hvalid : ∀ v t, valid v -> stable v t -> valid t.
  Hypothesis Hfixed : ∀ v t, steady v t -> stable v t.
  Hypothesis Hcall : ∀ frame f xs v r t, valid v -> low frame f xs v r t ->
    high frame f xs (view v) r (view t) ∧ stable v t.

  Lemma project_bind which x v r t :
    bind_method ext which x v r t ->
    bind_method base which x (view v) r (view t) ∧ stable v t.
  Proof.
    intros Hrun. destruct (overlay_lookup view steady config p q s _ _ _ _ _ Hrun)
      as [Hstep [->|Hsteady]]; split; eauto.
  Qed.

  Lemma project_capture x v r t :
    capture ext x v r t ->
    capture base x (view v) r (view t) ∧ stable v t.
  Proof.
    intros Hrun. destruct Hrun as [e m u H1 Hd|a m e n z u H1 H2 Ha Hd|a b m n u H1 H2 Hd];
      cbn [stack_context drop_temporary] in *; subst;
      apply project_bind in H1 as [H1 S1].
    - split; last done. eapply EnterLookupFailed; first done. done.
    - apply project_bind in H2 as [H2 S2]. split; last by eapply Htrans; eauto.
      eapply (ExitLookupFailed _ _ _ a _ _ (view n) (view n)); done.
    - apply project_bind in H2 as [H2 S2]. split; last by eapply Htrans; eauto.
      eapply (Captured _ _ _ _ _ (view m) (view n)); done.
  Qed.

  Lemma project_enter_context x v r t :
    valid v -> enter_context ext x v r t ->
    enter_context base x (view v) r (view t) ∧ stable v t.
  Proof.
    intros Hv Hrun. destruct Hrun as [e u H1|f g m e n u H1 H2 Hd|f g m a u H1 H2];
      apply project_capture in H1 as [Hcap S1].
    - split; last done. by constructor.
    - change (u = n) in Hd. subst u.
      destruct (Hcall s f [] m _ _ (Hvalid _ _ Hv S1) H2) as [Hinvoke S2].
      split; last by eapply Htrans; eauto.
      eapply (EnterFailed _ _ _ f g (view m) e (view n)); done.
    - destruct (Hcall s f [] m _ _ (Hvalid _ _ Hv S1) H2) as [Hinvoke S2].
      split; last by eapply Htrans; eauto. eapply (Entered _ _ _ f g (view m)); done.
  Qed.

  Lemma project_finish_exit saved (reason : api_result Id Id) reply v out t :
    finish_exit ext saved reason reply v out t ->
    finish_exit base saved reason reply (view v) out (view t) ∧ stable v t.
  Proof.
    destruct reason as [a|e], reply as [obj|err];
      cbn [finish_exit drop_temporary finish_handling test_exit_result stack_context
        exit_verdict overlay_manager].
    - intros [-> (m & -> & ->)]. split; last apply Hrefl. split; first done. by exists (view v).
    - intros [-> ->]. split; [done|apply Hrefl].
    - intros (verdict & m & [Htest Hsteady] & -> & ->).
      split; last by apply Hfixed. by exists verdict,(view m).
    - intros [-> ->]. split; [done|apply Hrefl].
  Qed.

  Lemma project_leave_context saved (reason : api_result Id Id) v out t :
    valid v -> leave_context ext saved reason v out t ->
    leave_context base saved reason (view v) out (view t) ∧ stable v t.
  Proof.
    intros Hv (reply & mid & Hexit & Hfinish).
    rewrite (overlay_arguments view steady config p q s) in Hexit.
    destruct (Hcall (in_handler s (exit_args base (view v) reason)) saved
      (exit_parameters (none_value config) (exit_args base (view v) reason)) v reply mid
      Hv Hexit) as [Hcall' S1].
    apply project_finish_exit in Hfinish as [Hfinish S2].
    split; [by exists reply,(view mid)|by eapply Htrans; eauto].
  Qed.

  Theorem project_with_context block x v r t :
    valid v -> with_context ext (stack_block q s block) x v r t ->
    with_context base (stack_block p s block) x (view v) r (view t) ∧ stable v t.
  Proof.
    intros Hv Hrun.
    destruct Hrun as [e u H1|g y m reason mid out u H1 H2 H3];
      apply project_enter_context in H1 as [Hentry S1]; try done.
    - split; last done. by constructor.
    - destruct (Hcall s block [y] m reason mid (Hvalid _ _ Hv S1) H2) as [Hbody S2].
      have S12 := Htrans _ _ _ S1 S2.
      destruct (project_leave_context g reason mid out u (Hvalid _ _ Hv S12) H3)
        as [Hleave S3].
      split; last by eapply Htrans; eauto.
      eapply (RunBody _ _ _ _ g y (view m) reason (view mid)); done.
  Qed.
End Simulation.
