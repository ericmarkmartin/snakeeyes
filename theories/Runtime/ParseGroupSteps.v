From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed ParseUnits ParseGrouping ParseNested.

(* Eliminate the failure branches on any successful path. Conversely,
   these observations suffice to construct a successful execution. *)
Section Success.
  Context {W O A Y E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable step : convert W O A Y E.
  Local Notation ok := (Returned tt).
  Implicit Types (ps : list (progress Y)) (read : traversal W O Y E).

  Lemma parse_ok fs x w r after :
    parse ops step m fs x w r after /\ outcome r = ok <->
    exists ps, group ops step fs x w ps ok after /\ r = finished ps ok.
  Proof.
    split.
    - intros [(ps & seen & mid & out & failed & Hrun & Hs & Hfinish & ->) He].
      cbn [outcome finished] in He. subst out. cbn [complete] in Hfinish. subst after.
      destruct seen as [[]|[e|path why]].
      + destruct Hs as [_ ->]. by exists ps.
      + by destruct Hs as [H _].
      + by destruct Hs as [e [H _]].
    - intros (ps & H & ->). split; last done. by exists ps,ok,after,ok,after.
  Qed.

  Lemma gate_ok count width read x w ps after :
    gate ops count width read x w ps ok after <->
    exists ready, inspect ops count x w ok ready /\ read x 0 ready ps ok after.
  Proof.
    split.
    - intros ([[]|f] & ready & H & Hread); first by exists ready. by destruct Hread as (_ & Hbad & _).
    - intros (ready & H & Hread). by exists ok,ready.
  Qed.

  Lemma more_ok width rest (head : action W O Y E) read x i w ps after :
    more ops width rest head read x i w ps ok after <->
    exists y ready prefix mid released suffix,
      sequence_read (sequence ops) x w (Z.of_nat i) (Returned y) ready /\
      head y ready prefix ok mid /\ release ops y None mid released /\
      read x (S i) released suffix ok after /\ ps = prefix ++ suffix.
  Proof.
    split.
    - intros ([y|f] & ready & Hfetch & H); last by destruct H as (_ & Hbad & _).
      destruct H as (prefix & [[]|issue] & mid & released & Hfirst & Hrel & H);
        last by destruct H as (_ & Hbad & _).
      destruct H as (suffix & Hrest & ->).
      exists y,ready,prefix,mid,released,suffix. by apply fetched in Hfetch.
    - intros (y & ready & prefix & mid & released & suffix & Hr & Hhead & Hrel & Hread & ->).
      exists (Returned y),ready. split; first by apply fetched.
      exists prefix,ok,mid,released. split; first done. split; first done. by exists suffix.
  Qed.

  Lemma leaf_ok a x w ps after :
    leaf (immediate m) a x w ps ok after <->
    exists y b, advance m a x w (Returned (y,b)) after /\ ps = [Wrote y b].
  Proof.
    split.
    - intros (r & ([[y b]|[written e]] & H & ->) & -> & Hs); last done. by exists y,b.
    - intros (y & b & H & ->). exists (Returned (y,b)). split; last done. by exists (Returned (y,b)).
  Qed.
End Success.
