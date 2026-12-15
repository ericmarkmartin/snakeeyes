From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Collections TemporaryKey.

Section Index.
  Context {W O E I : Type}.
  Variable table : array_model W O E.
  Variable make : I -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  (* The read is at a C list index. A negative index misses, even
     when a Python subscription would have selected the last slot. *)
  Definition visible w x (_ : Z) :=
    exists xs, contents table ListPayload w x = Some xs.

  Definition get x i : effect W O E := fun w out last =>
    exists xs, contents table ListPayload w x = Some xs /\ array_read table xs w i out last.

  Definition available := ready visible make.
  Definition temporary_index := temporary_key make get release.

  Lemma hit x w xs i y :
    contents table ListPayload w x = Some xs -> at_index xs i = Some y ->
    effect_at (get x i) w (Returned y) w.
  Proof.
    intros Hrow Hhit out after. split.
    - intros (ys & Hys & Hread). rewrite Hrow in Hys. injection Hys as <-.
      inversion Hread; subst; last congruence. split; congruence.
    - intros [-> ->]. exists xs. split; first done. by apply ReadHit.
  Qed.

  Lemma miss x w xs i e mid :
    contents table ListPayload w x = Some xs -> at_index xs i = None ->
    (forall err last, index_failure table OutOfBounds w err last <-> err = e /\ last = mid) ->
    effect_at (get x i) w (Raised e) mid.
  Proof.
    intros Hrow Hmiss Hfail out after. split.
    - intros (ys & Hys & Hread). rewrite Hrow in Hys. injection Hys as <-.
      inversion Hread as [|err last _ Herr]; subst; first congruence.
      apply Hfail in Herr as [-> ->]. done.
    - intros [-> ->]. exists xs. split; first done. apply ReadMiss; first done.
      by apply Hfail.
  Qed.

  (* The array and the input may each have changed during conversion.
     Read the new payload in [mid] and account for cleanup afterward. *)
  Lemma returned input i w x mid xs y after :
    effect_at (make input) w (Returned x) mid ->
    contents table ListPayload mid x = Some xs -> at_index xs i = Some y ->
    (forall final, release x None mid final <-> final = after) ->
    available input i w /\ effect_at (temporary_index input i) w (Returned y) after.
  Proof.
    intros Hfirst Hrow Hi Hdrop. eapply checked_at; first exact Hfirst.
    - by exists xs.
    - exact (hit _ _ _ _ _ Hrow Hi).
    - exact Hdrop.
  Qed.

  Lemma rejected input i w x mid xs e last after :
    effect_at (make input) w (Returned x) mid ->
    contents table ListPayload mid x = Some xs -> at_index xs i = None ->
    (forall err u, index_failure table OutOfBounds mid err u <-> err = e /\ u = last) ->
    (forall final, release x (Some e) last final <-> final = after) ->
    available input i w /\ effect_at (temporary_index input i) w (Raised e) after.
  Proof.
    intros Hfirst Hrow Hi Hfail Hdrop. eapply checked_at; first exact Hfirst.
    - by exists xs.
    - exact (miss _ _ _ _ _ _ Hrow Hi Hfail).
    - exact Hdrop.
  Qed.

  Lemma stopped input i w e after :
    effect_at (make input) w (Raised e) after ->
    available input i w /\ effect_at (temporary_index input i) w (Raised e) after.
  Proof. apply first_failed. Qed.

  (* Expose both possible origins of an error without assuming that
     construction, exception allocation or cleanup are deterministic. *)
  Lemma failed input i w e after :
    temporary_index input i w (Raised e) after <->
    make input w (Raised e) after \/
    exists x mid xs last, make input w (Returned x) mid /\
      contents table ListPayload mid x = Some xs /\ at_index xs i = None /\
      index_failure table OutOfBounds mid e last /\ release x (Some e) last after.
  Proof.
    rewrite /temporary_index failed_at. split.
    - intros [H|(x & mid & last & Hfirst & (xs & Hrow & Hread) & Hdrop)]; first by left.
      right. exists x,mid,xs,last. inversion Hread; subst. auto.
    - intros [H|(x & mid & xs & last & Hfirst & Hrow & Hi & Hfail & Hdrop)]; first by left.
      right. exists x,mid,last. split; first done. split; last done.
      exists xs. split; first done. by apply ReadMiss.
  Qed.
End Index.

Section Snapshot.
  Context {W O E : Type}.
  Variable model : collection_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Definition readable := available (arrays model) (collect_call model SequenceList).
  Definition snapshot_at := temporary_index (arrays model) (collect_call model SequenceList) release.

  (* An implementation exposing payloads of exact lists can discharge
     the precondition without predicting which elements iteration yields. *)
  Lemma readable_exact input i w :
    (forall x mid, exact_array model ListPayload mid x = true ->
       exists xs, contents (arrays model) ListPayload mid x = Some xs) ->
    readable input i w.
  Proof. intros Hlists x mid [stage [_ Hshape]]. by apply Hlists. Qed.
End Snapshot.
