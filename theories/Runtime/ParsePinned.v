From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Truth Text BufferAccess ParseUnits ParseSimple
  ParseScalars ParseStrings ParseViews ParseChoice.
Local Open Scope Z_scope.

Definition units : list (format + scalar) := [inl TextBuffer;inr Predicate].

Section Pinned.
  Context {W O B K T E : Type}.
  Variable views : view_model W O B K T E.
  Variable values : scalar_model W O E.
  Local Notation access := (exports (sources views)).
  Local Notation model := (choice (buffers views) (scalars values)).
  Local Notation output := (view T O B + Z)%type.
  Local Notation result := (answer output E).

  (* Hold the export across __bool__. On success the client releases
     it. On failure the parse cleanup loop runs while the exception
     is already pending. Both paths use the current release slot. *)
  Definition pinned x y : effect W bool E :=
    chain (acquire access x 0) (λ i, Effects.cleanup (release access) i (truth values y)).

  Inductive transaction x y w : result -> W -> Prop :=
  | NoView e failed :
      acquire access x 0 w (Raised e) failed ->
      transaction x y w (Answer [Refused;Unchanged] (Raised e)) failed
  | TestRaised i acquired e failed after :
      acquire access x 0 w (Returned i) acquired ->
      truth values y acquired (Raised e) failed ->
      release access i (Some e) failed after ->
      transaction x y w (Answer [Disposed (inl (Exported i));Refused] (Raised e)) after
  | TestReturned i acquired b ready :
      acquire access x 0 w (Returned i) acquired ->
      truth values y acquired (Returned b) ready ->
      transaction x y w
        (Answer [Stored (inl (Exported i));Stored (inr (truth_int IsTrue b))] (Returned tt)) ready.

  Lemma buffer_unit x w out after :
    route views TextBuffer x w = Request false ->
    advance model (inl TextBuffer) x w out after <->
    exists r, acquire access x 0 w r after /\
      out = match r with
      | Raised e => Raised (None,e)
      | Returned i => Returned (inl (Exported i),true)
      end.
  Proof.
    intros Hr. rewrite left_step.
    have Heq : advance (buffers views) TextBuffer x w =
               advance (buffers views) ReadBuffer x w.
    { cbn [advance buffers]. rewrite /convert Hr. done. }
    rewrite Heq. split.
    - intros (u & Hu & ->). apply (read_result views) in Hu as (r & Hget & ->).
      exists r. by destruct r.
    - intros (r & Hget & ->). destruct r as [i|e].
      + exists (Returned (Exported i,true)). split; last done. apply read_result.
        by exists (Returned i).
      + exists (Raised (None,e)). split; last done. apply read_result. by exists (Raised e).
  Qed.

  Lemma truth_unit y w out after :
    advance model (inr Predicate) y w out after <->
    exists r, truth values y w r after /\
      out = match r with
      | Raised e => Raised (None,e)
      | Returned b => Returned (inr (truth_int IsTrue b),false)
      end.
  Proof.
    rewrite right_step. split.
    - intros (u & (r & -> & H) & ->). apply truth_exact in H as (v & Htruth & ->).
      exists v. by destruct v.
    - intros (r & Htruth & ->). destruct r as [b|e].
      + exists (Returned (truth_int IsTrue b,false)). split; last done.
        exists (Returned (truth_int IsTrue b)). split; last by apply truth_exact; exists (Returned b).
        done.
      + exists (Raised (None,e)). split; last done. exists (Raised e). split; first done.
        apply truth_exact. by exists (Raised e).
  Qed.

  Theorem parsed x y w r after :
    route views TextBuffer x w = Request false ->
    convert_all model units [x;y] w r after <-> transaction x y w r after.
  Proof.
    intros Hroute. split.
    - intros (steps & out & mid & Hscan & Hfinish & ->).
      inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k acquired ? ? ? Ha Hrest]; subst;
        apply (buffer_unit _ _ _ _ Hroute) in Ha as ([i|err] & Hget & He); try discriminate.
      + injection He as -> ->. simpl in Hfinish. subst. by constructor.
      + injection He as -> ->.
        inversion Hrest as [|? ? ? ? ? ? ? ? Hb|? ? ? ? ? v l ? ? ? ? Hb Htail]; subst;
          apply truth_unit in Hb as ([b|err] & Htruth & He'); try discriminate.
        * injection He' as -> ->. destruct Hfinish as (last & Hdrop & ->).
          by eapply TestRaised; eauto.
        * injection He' as -> ->. inversion Htail; subst. cbn [ParseUnits.complete] in Hfinish. subst.
          exact (TestReturned x y w i acquired b _ Hget Htruth).
    - intros H. inversion H as [e failed Hget|i acquired e failed end' Hget Htest Hdrop|
        i acquired b ready Hget Htest]; subst.
      + exists [FailedAt None;Skipped],(Raised e),after. split; last done.
        constructor. apply buffer_unit; first done. by exists (Raised e).
      + eapply (rollback_pair model (inl TextBuffer) (inr Predicate) x y w
          (inl (Exported i)) acquired None e failed after); last exact Hdrop.
        * apply buffer_unit; first done. by exists (Returned i).
        * apply truth_unit. by exists (Raised e).
      + exists [Wrote (inl (Exported i)) true;Wrote (inr (truth_int IsTrue b)) false],
          (Returned tt),after. split; last done.
        econstructor 3 with (mid:=acquired).
        * apply buffer_unit; first done. by exists (Returned i).
        * econstructor 3 with (mid:=after); last constructor.
          apply truth_unit. by exists (Returned b).
  Qed.

  Lemma pinned_failure x y w e after :
    pinned x y w (Raised e) after <->
    acquire access x 0 w (Raised e) after \/
      exists i acquired failed, acquire access x 0 w (Returned i) acquired /\
        truth values y acquired (Raised e) failed /\ release access i (Some e) failed after.
  Proof.
    rewrite /pinned chain_raised. split.
    - intros [H|(i & mid & H & ready & Ht & Hd)]; first by left.
      right. by exists i,mid,ready.
    - intros [H|(i & mid & ready & H & Ht & Hd)]; first by left.
      right. exists i,mid. split; first done. by exists ready.
  Qed.

  Lemma pinned_success x y w b after :
    pinned x y w (Returned b) after <->
    exists i acquired ready, acquire access x 0 w (Returned i) acquired /\
      truth values y acquired (Returned b) ready /\ release access i None ready after.
  Proof.
    rewrite /pinned chain_returned. split.
    - intros (i & mid & H & ready & Ht & Hd). by exists i,mid,ready.
    - intros (i & mid & ready & H & Ht & Hd). exists i,mid. split; first done. by exists ready.
  Qed.
End Pinned.
