From Stdlib Require Import ZArith List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs
  BufferAccess BufferSnapshot.
Local Open Scope Z_scope.

Section Keep.
  Context {W O B K T E A : Type}.
  Variable m : access_model W O B K T E.
  Variable cm : codec_model W O E.
  Variable image : W -> issued T O B -> option text.
  Variable refuse : O -> E -> W -> E -> W -> Prop.
  Variable drop : O -> option E -> W -> W -> Prop.
  Variable use : O -> text -> effect W A E.
  Local Notation copy := (input_call cm (CopyBytes Bytes)).
  Local Notation sample := (snapshot cm image).
  Local Notation get := (acquire m).
  Local Notation close := (BufferAccess.release m).

  (* Sample under the active view and give the worker the original
     receiver. The view is released while the private copy is still
     owned. This order is observable if either cleanup can reenter. *)
  Definition keep_copy x i : effect W A E :=
    fun w out after => exists first copied, sample i w first copied /\
      match first with
      | Raised e => out = Raised e /\ close i (Some e) copied after
      | Returned (tmp,data) =>
          cleanup drop tmp (cleanup close i (use x data)) copied out after
      end.

  Definition with_copy x : effect W A E :=
    fun w out after => exists answer ready, get x 0 w answer ready /\
      match answer with
      | Returned i => keep_copy x i ready out after
      | Raised old => reject (refuse x old) ready out after
      end.

  Theorem copy_returned x w y after :
    with_copy x w (Returned y) after <->
    exists i ready data tmp copied mid closed,
      get x 0 w (Returned i) ready /\ sampled image i ready data /\
      copy data ready (Returned tmp) copied /\
      use x data copied (Returned y) mid /\ close i None mid closed /\ drop tmp None closed after.
  Proof.
    split.
    - intros ([i|e] & ready & Hg & H); last by destruct H as (err & H & _).
      destruct H as ([[tmp data]|e] & copied & Hs & H); last by destruct H as [H _].
      destruct Hs as (s & Hsample & -> & Hmake).
      destruct H as (closed & (mid & Huse & Hclose) & Hd).
      by exists i,ready,s,tmp,copied,mid,closed.
    - intros (i & ready & data & tmp & copied & mid & closed & Hg & Hsample &
        Hmake & Huse & Hclose & Hd).
      exists (Returned i),ready. split; first done. exists (Returned (tmp,data)),copied.
      split; first by exists data. exists closed. split; last done. by exists mid.
  Qed.

  Theorem copy_raised x w e after :
    with_copy x w (Raised e) after <->
    (exists old ready, get x 0 w (Raised old) ready /\ refuse x old ready e after) \/
    (exists i ready data failed,
      get x 0 w (Returned i) ready /\ sampled image i ready data /\
      copy data ready (Raised e) failed /\ close i (Some e) failed after) \/
    (exists i ready data tmp copied mid closed,
      get x 0 w (Returned i) ready /\ sampled image i ready data /\
      copy data ready (Returned tmp) copied /\ use x data copied (Raised e) mid /\
      close i (Some e) mid closed /\ drop tmp (Some e) closed after).
  Proof.
    split.
    - intros ([i|old] & ready & Hg & H).
      + right. destruct H as ([[tmp data]|err] & copied & Hs & H).
        * right. destruct Hs as (s & Hsample & -> & Hmake).
          destruct H as (closed & (mid & Huse & Hclose) & Hd).
          by exists i,ready,s,tmp,copied,mid,closed.
        * left. destruct Hs as (data & Hsample & Hmake).
          destruct H as [[= <-] Hclose]. by exists i,ready,data,copied.
      + left. destruct H as (err & [= <-] & Hf). by exists old,ready.
    - intros [(old & ready & Hg & Hf)|[(i & ready & data & failed & Hg & Hs & Hm & Hc)|
        (i & ready & data & tmp & copied & mid & closed & Hg & Hs & Hm & Hu & Hc & Hd)]].
      + exists (Raised old),ready. split; first done. by exists e.
      + exists (Returned i),ready. split; first done.
        exists (Raised e),failed. split; first by exists data. done.
      + exists (Returned i),ready. split; first done. exists (Returned (tmp,data)),copied.
        split; first by exists data. exists closed. split; last done. by exists mid.
  Qed.

  Lemma after_get x w i ready :
    effect_at (get x 0) w (Returned i) ready ->
    forall out after, with_copy x w out after <-> keep_copy x i ready out after.
  Proof.
    intros Hg out after. split.
    - intros (r & first & H & Hnext). by apply Hg in H as [-> ->].
    - intros H. exists (Returned i),ready. split; last done. by apply Hg.
  Qed.

  Lemma refused_at x w old ready e after :
    effect_at (get x 0) w (Raised old) ready ->
    (forall err last, refuse x old ready err last <-> err = e /\ last = after) ->
    effect_at (with_copy x) w (Raised e) after.
  Proof.
    intros Hg Hf out last. split.
    - intros (r & first & H & Hnext). apply Hg in H as [-> ->].
      destruct Hnext as (err & -> & H). by apply Hf in H as [-> ->].
    - intros [-> ->]. exists (Raised old),ready. split; first by apply Hg.
      exists e. split; first done. by apply Hf.
  Qed.

  Lemma failed_copy_at x w i ready e failed after :
    effect_at (get x 0) w (Returned i) ready ->
    effect_at (sample i) ready (Raised e) failed ->
    (forall last, close i (Some e) failed last <-> last = after) ->
    effect_at (with_copy x) w (Raised e) after.
  Proof.
    intros Hg Hs Hc out last. rewrite (after_get _ _ _ _ Hg). split.
    - intros (r & first & H & Hnext). apply Hs in H as [-> ->].
      destruct Hnext as [-> H]. split; first done. by apply Hc.
    - intros [-> ->]. exists (Raised e),failed. split; first by apply Hs.
      split; first done. by apply Hc.
  Qed.

  Theorem kept_at x w i ready tmp data copied out mid closed after :
    effect_at (get x 0) w (Returned i) ready ->
    effect_at (sample i) ready (Returned (tmp,data)) copied ->
    effect_at (use x data) copied out mid ->
    (forall last, close i (pending out) mid last <-> last = closed) ->
    (forall last, drop tmp (pending out) closed last <-> last = after) ->
    effect_at (with_copy x) w out after.
  Proof.
    intros Hg Hs Hu Hc Hd r last. rewrite (after_get _ _ _ _ Hg).
    have Hworker := cleanup_at _ drop tmp _ _ _ _ (cleanup_at _ close i _ _ _ _ Hu Hc) Hd.
    rewrite -(Hworker r last). split.
    - intros (first & ready' & H & Hnext). by apply Hs in H as [-> ->].
    - intros H. exists (Returned (tmp,data)),copied. split; last done. by apply Hs.
  Qed.
End Keep.
