From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed ParseUnits ParseGrouping ParseNested
  ParseGroupTruth.

(* Evidence about known objects only constrains the calls that lead to
   the failed lookup. Clearing, unwinding, reporting and rollback may
   all reenter the runtime. *)
Section Lost.
  Context {W O A Y E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable a b : A.
  Local Notation ok := (Returned tt).
  Local Notation read := (sequence_read (sequence ops)).
  Local Notation units := (nested a b).
  Local Notation result := (answer Y E).

  Definition opens x count w :=
    forall r ready, inspect ops count x w r ready -> r = ok.

  Definition retrieves x i w :=
    forall r ready, read x w i r ready -> exists y, r = Returned y.

  Definition loses x i w :=
    forall y ready, read x w i (Returned y) ready -> False.

  (* Each premise refers to the world after the preceding operation.
     No pre-call snapshot of the second member is used. *)
  Definition loses_child x w y registered :=
    opens x 2 w /\
    forall ready, inspect ops 2 x w ok ready ->
      retrieves x 0%Z ready /\
      forall item before, read x ready 0%Z (Returned item) before ->
        (forall r mid, advance m a item before r mid -> r = Returned (y,registered)) /\
        forall mid next, advance m a item before (Returned (y,registered)) mid ->
          release ops item None mid next ->
          retrieves x 1%Z next /\
          forall child opened, read x next 1%Z (Returned child) opened ->
            opens child 1 opened /\
            forall inside, inspect ops 1 child opened ok inside -> loses child 0%Z inside.

  Definition lost_child x w y registered e after :=
    exists ready item before mid next child opened inside prior failed cleared released reported,
      inspect ops 2 x w ok ready /\
      read x ready 0%Z (Returned item) before /\
      advance m a item before (Returned (y,registered)) mid /\
      release ops item None mid next /\
      read x next 1%Z (Returned child) opened /\
      inspect ops 1 child opened ok inside /\
      read child inside 0%Z (Raised prior) failed /\
      clear ops prior failed cleared /\
      release ops child None cleared released /\
      diagnose ops [1;0] NotRetrievable released e reported /\
      if registered then dispose m a y e reported after else after = reported.

  Definition interrupted y registered e : result :=
    Answer [if registered then Disposed y else Stored y; Unchanged] (Raised e).

  Lemma required_read x i w got after :
    retrieves x (Z.of_nat i) w -> fetch ops x i w got after ->
    exists y, got = Returned y /\ read x w (Z.of_nat i) (Returned y) after.
  Proof.
    intros H (r & mid & Hr & Hgot). destruct (H _ _ Hr) as [y ->].
    destruct Hgot as [-> ->]. by exists y.
  Qed.

  Theorem failed_lookup x w y registered r after :
    loses_child x w y registered ->
    parse ops (immediate m) m units x w r after ->
    exists e, r = interrupted y registered e /\ lost_child x w y registered e after.
  Proof.
    intros [Hopen Hpath]
      (ps & seen & last & out & reported & (pre & ready & Hlen & Hrun) & Hs & Hfin & ->).
    have He := Hopen _ _ Hlen. subst pre.
    destruct (Hpath ready Hlen) as [Hfirst Hnext].
    destruct Hrun as (first & before & Hgot & Hrun).
    destruct (required_read _ 0 _ _ _ Hfirst Hgot) as (item & -> & Hitem).
    destruct (Hnext item before Hitem) as [Hvisit Hsecond].
    destruct Hrun as (prefix & status & mid & next &
      (u & (v & Hv & ->) & -> & ->) & Hrel & Hrun).
    have He := Hvisit _ _ Hv. subst v.
    destruct (Hsecond mid next Hv Hrel) as [Hget Hinside].
    destruct Hrun as (suffix & (second & opened & Hgot' & Hrun) & ->).
    destruct (required_read _ 1 _ _ _ Hget Hgot') as (child & -> & Hchild).
    destruct (Hinside child opened Hchild) as [Hcount Hmissing].
    destruct Hrun as (prefix & status & end' & released &
      (pre & inside & Hlen' & Hrun) & Hdrop & Hrun').
    have He := Hcount _ _ Hlen'. subst pre.
    destruct Hrun as ([member|f] & cleared & Hlost & Hrun).
    - apply fetched in Hlost. by exfalso; eapply Hmissing; eauto.
    - apply unavailable in Hlost as (-> & prior & failed & Herr & Hclear).
      destruct Hrun as (-> & -> & ->). destruct Hrun' as (-> & -> & ->).
      destruct Hs as (e & -> & Hdiag).
      exists e. split; first by destruct registered.
      exists ready,item,before,mid,next,child,opened,inside,prior,failed,cleared,released,reported.
      repeat split; try done. destruct registered; last done.
      by destruct Hfin as (final & Hfinish & ->).
  Qed.

  Lemma witness x w y registered e after :
    lost_child x w y registered e after ->
    parse ops (immediate m) m units x w (interrupted y registered e) after.
  Proof.
    intros (ready & item & before & mid & next & child & opened & inside &
      prior & failed & cleared & released & reported & Hsize & Hitem & Hv & Hrel &
      Hchild & Hlen & Herr & Hclear & Hdrop & Hdiag & Hfinish).
    exists [Wrote y registered;Skipped],(Raised (Diagnostic [1;0] NotRetrievable)),released,
      (Raised e),reported.
    split; last first.
    { split; first by exists e. destruct registered; last done.
      split; last done. by exists after. }
    exists ok,ready. split; first done.
    exists (Returned item),before. split; first by apply fetched.
    exists [Wrote y registered],ok,mid,next. split.
    { exists (Returned (y,registered)). split; last done. by exists (Returned (y,registered)). }
    split; first done. exists [Skipped]. split; last done.
    exists (Returned child),opened. split; first by apply fetched.
    exists [Skipped],(Raised (Diagnostic [0] NotRetrievable)),cleared,released.
    split; last done. exists ok,inside. split; first done.
    exists (Raised (Diagnostic [0] NotRetrievable)),cleared.
    split; last done. apply unavailable. split; first done. by exists prior,failed.
  Qed.

  Corollary exact_failure x w y registered r after :
    loses_child x w y registered ->
    (parse ops (immediate m) m units x w r after <->
     exists e, r = interrupted y registered e /\ lost_child x w y registered e after).
  Proof.
    intros H. split; first by apply failed_lookup.
    intros (e & -> & Hlost). by apply witness.
  Qed.
End Lost.
