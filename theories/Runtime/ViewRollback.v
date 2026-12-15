From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BufferAccess ParseUnits ParseStrings ParseViews.
Local Open Scope Z_scope.

Definition three := [TextBuffer;ReadBuffer;WriteBuffer].

Section Rollback.
  Context {W O B K T E : Type}.
  Variable m : view_model W O B K T E.
  Local Notation access := (exports (sources m)).
  Local Notation model := (buffers m).

  Definition accepts_read x w :=
    forall e failed, ~ acquire access x 0 w (Raised e) failed.

  Definition refuses_write z w :=
    forall i ready, ~ acquire access z 1 w (Returned i) ready.

  Lemma missing_slot z w :
    get_slot access w z = None -> refuses_write z w.
  Proof.
    intros Hslot i ready Hget.
    apply acquired in Hget as [_ [(k & Hk & _) _]]. congruence.
  Qed.

  Lemma obtained a x w out mid :
    route m a x w = Request false -> accepts_read x w ->
    advance model a x w out mid ->
    exists i, out = Returned (Exported i,true) /\ acquire access x 0 w (Returned i) mid.
  Proof.
    intros Hr Hread. cbn [advance buffers].
    rewrite /convert Hr. intros ([[|x' p d|i]|e] & -> & H); try done.
    - by exists i.
    - by destruct (Hread _ _ H).
  Qed.

  Lemma refused z w out after :
    refuses_write z w ->
    advance model WriteBuffer z w out after ->
    exists e prior failed ready, out = Raised (None,e) /\
      acquire access z 1 w (Raised prior) failed /\
      clear_error m prior failed ready /\ need_writable m z ready e after.
  Proof.
    intros Hreject. cbn [advance buffers].
    destruct out as [[v b]|[partial e]].
    - intros H. apply write_success in H as (i & _ & _ & Hget & _).
      by destruct (Hreject i after Hget).
    - rewrite write_failure. intros (-> & prior & failed & ready & H).
      by exists e,prior,failed,ready.
  Qed.

  (* Do not predict a ticket, a redirected provider, or the effects of
     any callback. The hypotheses only say which requests can succeed. *)
  Definition reaches_error x y z w :=
    route m TextBuffer x w = Request false /\ accepts_read x w /\
    forall i mid, acquire access x 0 w (Returned i) mid ->
      accepts_read y mid /\
      forall j ready, acquire access y 0 mid (Returned j) ready ->
        refuses_write z ready.

  Definition ordered x y z w i j e after :=
    exists mid both prior failed cleared reported one_left,
      acquire access x 0 w (Returned i) mid /\
      acquire access y 0 mid (Returned j) both /\
      acquire access z 1 both (Raised prior) failed /\
      clear_error m prior failed cleared /\
      need_writable m z cleared e reported /\
      release access i (Some e) reported one_left /\
      release access j (Some e) one_left after.

  Definition rejected (i j : issued T O B) (e : E) :=
    Answer [Disposed (Exported i);Disposed (Exported j);Refused] (Raised e).

  Theorem ordered_rollback x y z w r after :
    reaches_error x y z w ->
    convert_all model three [x;y;z] w r after <->
    exists i j e, r = rejected i j e /\ ordered x y z w i j e after.
  Proof.
    intros [Hroute [Hx Hmiddle]]. split.
    - intros (steps & out & reported & Hscan & Hfinish & ->).
      inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k ? ? ? ? Ha Hrest]; subst;
        destruct (obtained _ _ _ _ _ Hroute Hx Ha) as (i & He & Hi); try discriminate.
      injection He as -> ->.
      destruct (Hmiddle _ _ Hi) as [Hy Hz].
      inversion Hrest as [|? ? ? ? ? ? ? ? Hb|? ? ? ? ? v l ? ? ? ? Hb Htail]; subst;
        destruct (obtained ReadBuffer y _ _ _ eq_refl Hy Hb) as (j & He & Hj); try discriminate.
      injection He as -> ->.
      inversion Htail as [|? ? ? ? ? ? ? ? Hc|? ? ? ? ? ? ? ? ? ? ? Hc Hnil]; subst;
        destruct (refused _ _ _ _ (Hz _ _ Hj) Hc) as (final & prior & failed & ready & He & Hbad);
        try discriminate.
      injection He as -> ->. destruct Hfinish as (one & H1 & last & H2 & ->).
      exists i,j,final. split; first done.
      destruct Hbad as (Hbad & Hclear & Hreport). unfold ordered.
      eexists _,_,prior,failed,ready,reported,one.
      split; first exact Hi. split; first exact Hj. split; first exact Hbad. done.
    - intros (i & j & e & -> & mid & both & prior & failed & cleared & reported &
        one & Hi & Hj & Hbad & Hclear & Hreport & H1 & H2).
      exists [Wrote (Exported i) true;Wrote (Exported j) true;FailedAt None],(Raised e),reported.
      split; last first.
      { split; last done. exists one. split; first done. by exists after. }
      econstructor 3 with (mid:=mid).
      { cbn [advance buffers]. rewrite /convert Hroute.
        by exists (Returned (Exported i)). }
      econstructor 3 with (mid:=both).
      { by exists (Returned (Exported j)). }
      constructor. apply write_failure. split; first done. by exists prior,failed,cleared.
  Qed.
End Rollback.
