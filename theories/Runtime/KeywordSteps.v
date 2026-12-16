From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits KeywordCode KeywordScan.

(* Exact summaries carry existence as well as uniqueness. Only the
   visited operations need to be deterministic, and only at their
   actual input states. No assumptions about skipped code are needed. *)
Definition fixed {W} (R : W -> Prop) w := forall z, R z <-> z = w.
Definition returns {A W} (R : A -> W -> Prop) a w :=
  forall b z, R b z <-> b = a /\ z = w.
Definition produces {Y W E}
    (R : list (progress Y) -> api_result unit E -> W -> Prop) steps out w :=
  forall ps r z, R ps r z <-> ps = steps /\ r = out /\ z = w.

Section Paths.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable c : control W O E.
  Implicit Types (key : text) (task miss hit : code O) (keep : bool).

  Lemma done_exact us w :
    produces (scan m c Done us w) (unvisited us) (Returned tt) w.
  Proof. done. Qed.

  Lemma error_exact why us w e after :
    returns (diagnose c why w) e after ->
    produces (scan m c (Error why) us w) (unvisited us) (Raised e) after.
  Proof.
    intros H ps out last. split.
    - intros (e' & -> & -> & He). apply H in He as [-> ->]. done.
    - intros (-> & -> & ->). exists e. repeat split; try done. by apply H.
  Qed.

  Lemma skip_exact a task us w steps out after :
    produces (scan m c task us w) steps out after ->
    produces (scan m c (Skip task) (a::us) w) (Skipped::steps) out after.
  Proof.
    intros H ps r last. split.
    - intros (tail & -> & Hs). apply H in Hs as (-> & -> & ->). done.
    - intros (-> & -> & ->). exists steps. split; first done. by apply H.
  Qed.

  Lemma discard_exact x task us w fresh steps out after :
    fixed (release c x None w) fresh ->
    produces (scan m c task us fresh) steps out after ->
    produces (temporary m c false x (scan m c task) us w) steps out after.
  Proof.
    intros Hr H ps r last. split.
    - intros (mid & Hdrop & Hrun). apply Hr in Hdrop as ->. by apply H.
    - intros Hrun. exists fresh. split; [by apply Hr|by apply H].
  Qed.

  Lemma convert_exact a x task us w y b mid fresh steps out after :
    returns (advance m a x w) (Returned (y,b)) mid ->
    fixed (release c x None mid) fresh ->
    produces (scan m c task us fresh) steps out after ->
    produces (temporary m c true x (scan m c task) (a::us) w)
      (Wrote y b :: steps) out after.
  Proof.
    intros Ha Hr H ps r last. split.
    - intros (reply & middle & ready & Hvisit & Hdrop & Hnext).
      apply Ha in Hvisit as [-> ->]. apply Hr in Hdrop as ->.
      destruct Hnext as (tail & -> & Hrun). apply H in Hrun as (-> & -> & ->). done.
    - intros (-> & -> & ->). exists (Returned (y,b)),mid,fresh.
      split; first by apply Ha. split; first by apply Hr.
      exists steps. split; first done. by apply H.
  Qed.

  Lemma refused_exact a x task us w partial e mid after :
    returns (advance m a x w) (Raised (partial,e)) mid ->
    fixed (release c x (Some e) mid) after ->
    produces (temporary m c true x (scan m c task) (a::us) w)
      (FailedAt partial :: unvisited us) (Raised e) after.
  Proof.
    intros Ha Hr ps r last. split.
    - intros (reply & middle & ready & Hvisit & Hdrop & Hnext).
      apply Ha in Hvisit as [-> ->]. apply Hr in Hdrop as ->. exact Hnext.
    - intros (-> & -> & ->). exists (Raised (partial,e)),mid,after.
      split; first by apply Ha. split; first by apply Hr. done.
  Qed.

  Lemma lookup_exact key keep miss hit us w reply mid steps out after :
    returns (get c key w) reply mid ->
    produces (branch m c keep (scan m c miss) (scan m c hit) reply us mid)
      steps out after ->
    produces (scan m c (Lookup key keep miss hit) us w) steps out after.
  Proof.
    intros Hg H ps r last. split.
    - intros (ans & fresh & Hget & Hrun). apply Hg in Hget as [-> ->]. by apply H.
    - intros Hrun. exists reply,mid. split; [by apply Hg|by apply H].
  Qed.

  Lemma failed_lookup key keep miss hit us w e after :
    returns (get c key w) (Raised e) after ->
    produces (scan m c (Lookup key keep miss hit) us w) (unvisited us) (Raised e) after.
  Proof. intros H. eapply lookup_exact; first exact H. done. Qed.

  Theorem parse_exact task us w steps out mid after :
    produces (scan m c task us w) steps out mid ->
    fixed (complete m us steps out mid) after ->
    returns (parse m c task us w) (finished steps out) after.
  Proof.
    intros Hscan Hend r last. split.
    - intros (ps & status & ready & H & Hdone & ->).
      apply Hscan in H as (-> & -> & ->). split; first done. by apply Hend.
    - intros [-> ->]. exists steps,out,mid. split; first by apply Hscan.
      split; last done. by apply Hend.
  Qed.
End Paths.
