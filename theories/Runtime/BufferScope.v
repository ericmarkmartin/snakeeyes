From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace BufferAccess.
Local Open Scope Z_scope.

Section Simple.
  Context {W O B K T E A : Type}.
  Variable m : access_model W O B K T E.
  Variable report : O -> E -> W -> E -> W -> Prop.
  Variable work : issued T O B -> effect W A E.
  Local Notation close := (release m).

  (* The view is active until after the worker. Failure to acquire
     has its own reporting path. A caller preserving the acquisition
     error may use the identity transition for report. *)
  Definition with_simple x : effect W A E :=
    fun w out after => exists answer ready, acquire m x 0 w answer ready /\
      match answer with
      | Returned i => cleanup close i (work i) ready out after
      | Raised old => reject (report x old) ready out after
      end.

  Lemma simple_returned x w y after :
    with_simple x w (Returned y) after <->
    exists i ready mid, acquire m x 0 w (Returned i) ready /\
      work i ready (Returned y) mid /\ close i None mid after.
  Proof.
    split.
    - intros ([i|e] & ready & Hg & H); last by destruct H as [e' [Hbad _]].
      destruct H as (mid & Hwork & Hclose). by exists i,ready,mid.
    - intros (i & ready & mid & Hg & Hwork & Hclose).
      exists (Returned i),ready. split; first done. by exists mid.
  Qed.

  Lemma simple_raised x w e after :
    with_simple x w (Raised e) after <->
    (exists old ready, acquire m x 0 w (Raised old) ready /\ report x old ready e after) \/
    exists i ready mid, acquire m x 0 w (Returned i) ready /\
      work i ready (Raised e) mid /\ close i (Some e) mid after.
  Proof.
    split.
    - intros ([i|old] & ready & Hg & H).
      + destruct H as (mid & Hwork & Hclose). right. by exists i,ready,mid.
      + destruct H as (e' & [= <-] & Hreport). left. by exists old,ready.
    - intros [(old & ready & Hg & Hreport)|(i & ready & mid & Hg & Hwork & Hclose)].
      + exists (Raised old),ready. split; first done. by exists e.
      + exists (Returned i),ready. split; first done. by exists mid.
  Qed.

  Lemma after_acquisition x i w ready :
    effect_at (acquire m x 0) w (Returned i) ready ->
    forall out after, with_simple x w out after <-> cleanup close i (work i) ready out after.
  Proof.
    intros Hg out after. split.
    - intros (r & first & Hget & H). by apply Hg in Hget as [-> ->].
    - intros H. exists (Returned i),ready. split; last done. by apply Hg.
  Qed.

  Lemma on_refusal x old w ready :
    effect_at (acquire m x 0) w (Raised old) ready ->
    forall out after, with_simple x w out after <-> reject (report x old) ready out after.
  Proof.
    intros Hg out after. split.
    - intros (r & first & Hget & H). by apply Hg in Hget as [-> ->].
    - intros H. exists (Raised old),ready. split; last done. by apply Hg.
  Qed.

  Lemma refusal_at x old w ready e after :
    effect_at (acquire m x 0) w (Raised old) ready ->
    (forall e' last, report x old ready e' last <-> e' = e /\ last = after) ->
    effect_at (with_simple x) w (Raised e) after.
  Proof.
    intros Hg Hr out last. rewrite (on_refusal x old w ready Hg). split.
    - intros (e' & -> & H). by apply Hr in H as [-> ->].
    - intros [-> ->]. exists e. split; first done. by apply Hr.
  Qed.

  Lemma simple_at x i w ready out mid after :
    effect_at (acquire m x 0) w (Returned i) ready -> effect_at (work i) ready out mid ->
    (forall last, close i (pending out) mid last <-> last = after) ->
    effect_at (with_simple x) w out after.
  Proof.
    intros Hg Hwork Hd answer last. rewrite (after_acquisition _ _ _ _ Hg).
    exact (cleanup_at _ _ _ _ _ _ _ Hwork Hd answer last).
  Qed.
End Simple.
