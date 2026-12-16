From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ParseKeywords ParseUnits ParseSchedule.

(* Decompose a masked positional schedule one original destination at
   a time. This keeps skipped cells and an untouched suffix explicit
   when a converter fails before a later planned diagnostic. *)
Lemma untouched {A Y : Type} flags (us : list A) :
  length flags <= length us ->
  restore flags (@Skipped Y) (repeat Skipped (length (select flags us))) =
    repeat Skipped (length us).
Proof.
  revert us. induction flags as [|[] flags IH]; intros [|a us] H; simpl in *; try done; try lia.
  all: f_equal; apply IH; lia.
Qed.

Section Prefix.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable diagnose : problem -> W -> E -> W -> Prop.
  Implicit Types (s : report O problem).

  Definition prepared s us w steps out after :=
    let flags := mask (writes s) in
    exists ps seen ready,
      scan m (select flags us) (inputs (writes s)) w ps seen ready /\
      settle diagnose (status s) seen ready out after /\
      steps = restore flags Skipped ps.

  Lemma planned s us w r after :
    scheduled m diagnose us s w r after <->
    exists steps out mid, prepared s us w steps out mid /\
      complete m us steps out mid after /\ r = finished steps out.
  Proof.
    split.
    - intros (ps & seen & ready & out & mid & Hrun & Hend & Hfin & ->).
      eexists _,out,mid. split; [by exists ps,seen,ready|done].
    - intros (steps & out & mid & (ps & seen & ready & Hrun & Hend & ->) & Hfin & ->).
      by exists ps,seen,ready,out,mid.
  Qed.

  Lemma blank last us w steps out after :
    prepared (Report [] last) us w steps out after <->
    steps = repeat Skipped (length us) /\ settle diagnose last (Returned tt) w out after.
  Proof.
    split.
    - intros (ps & seen & ready & Hscan & Hsettle & ->). inversion Hscan; subst. done.
    - intros [-> H]. eexists _,_,_. split; first constructor. done.
  Qed.

  Lemma omit a s us w steps out after :
    prepared (prefix None s) (a::us) w steps out after <->
    exists tail, steps = Skipped :: tail /\ prepared s us w tail out after.
  Proof.
    split.
    - intros (ps & seen & ready & Hscan & Hsettle & ->).
      eexists _. split; first done. by exists ps,seen,ready.
    - intros (tail & -> & ps & seen & ready & Hscan & Hsettle & ->).
      by exists ps,seen,ready.
  Qed.

  Lemma supply a x s us w steps out after :
    length (writes s) <= length us ->
    prepared (prefix (Some x) s) (a::us) w steps out after <->
    exists reply mid, advance m a x w reply mid /\
      match reply with
      | Returned (y,b) => exists tail,
          steps = Wrote y b :: tail /\ prepared s us mid tail out after
      | Raised (v,e) => steps = FailedAt v :: repeat Skipped (length us) /\
          out = Raised e /\ after = mid
      end.
  Proof.
    intros Hspace.
    have Hblank : restore (mask (writes s)) (@Skipped Y)
      (repeat Skipped (length (select (mask (writes s)) us))) =
      repeat Skipped (length us) by apply untouched; rewrite mask_length.
    split.
    - intros (ps & seen & ready & Hscan & Hsettle & ->).
      cbn [prefix writes mask select inputs status restore] in *.
      inversion Hscan as [|? ? ? ? ? v e last Hv|? ? ? ? ? y b mid tail final last Hv Htail]; subst.
      + destruct Hsettle as [-> ->]. exists (Raised (v,e)),ready.
        split; first done. by rewrite /= Hblank.
      + exists (Returned (y,b)),mid. split; first done.
        exists (restore (mask (writes s)) Skipped tail). split; first done.
        by exists tail,seen,ready.
    - intros ([[y b]|[v e]] & mid & Hv & Hnext).
      + destruct Hnext as (tail & -> & ps & seen & ready & Hscan & Hsettle & ->).
        exists (Wrote y b :: ps),seen,ready. split; last done. by eapply ScanNext.
      + destruct Hnext as (-> & -> & ->).
        exists (FailedAt v :: repeat Skipped (length (select (mask (writes s)) us))),
          (Raised e),mid.
        split; first by apply ScanStop. split; first done. by rewrite /= Hblank.
  Qed.
End Prefix.
