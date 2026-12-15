From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits
  ParseSimple ParseObjects ParseSchedule ParseSparse.

(* Compatibility with the O-only keyword API. Its report stops at the
   last visited unit. The general contract also lists untouched slots. *)
Section Objects.
  Context {W O E : Type}.
  Variable kw : keyword_model W O E.
  Local Notation args := (parser_ops kw).
  Local Notation model := (objects args).

  Lemma same_format p :
    body model p (repeat tt (arity p)) = format p.
  Proof.
    have Hs us : flat_map (spelling model) us = repeat 79%Z (length us).
    { induction us as [|a us IH]; first done. simpl. by rewrite IH. }
    rewrite /body !Hs !length_take !length_drop repeat_length /format /arity /ParseArgs.positional.
    rewrite !Nat.min_l; try lia.
    by replace (required p + optional p + keyword_only p - (required p + optional p))
      with (keyword_only p) by lia.
  Qed.

  Definition mark (x : option O) :=
    match x with None => Skipped | Some y => Wrote y false end.
  Definition trace n entries :=
    (mark <$> entries) ++ repeat Skipped (n - length entries).

  Lemma object_steps us xs w ps seen after :
    length xs <= length us ->
    scan model us xs w ps seen after <->
      ps = trace (length us) (Some <$> xs) /\ seen = Returned tt /\ after = w.
  Proof.
    revert us w ps seen after. induction xs as [|x xs IH]; intros us w ps seen after Hle.
    - rewrite /trace /= Nat.sub_0_r. split; [intros H; by inversion H|].
      intros [-> [-> ->]]. constructor.
    - destruct us as [|u us]; simpl in Hle; first lia.
      have Hlen : length xs <= length us by lia.
      have Heq : trace (length (u::us)) (Some <$> (x::xs)) =
          Wrote x false :: trace (length us) (Some <$> xs) by done.
      rewrite Heq. split.
      + intros H. inversion H as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? ? ? ? ? ? ? Ha Hrest]; subst;
          destruct Ha as (out & He & -> & ->); first discriminate.
        injection He as -> ->. apply IH in Hrest as [-> [-> ->]]; done.
      + intros [-> [-> ->]]. econstructor 3 with (mid:=w).
        * by exists (Returned x).
        * by apply IH.
  Qed.

  Lemma restore_objects (us : list unit) entries :
    length entries <= length us ->
    restore (mask entries) Skipped
      (trace (length (select (mask entries) us)) (Some <$> inputs entries)) =
    trace (length us) entries.
  Proof.
    revert us. induction entries as [|[x|] entries IH]; intros [|u us] Hlen;
      simpl in Hlen; try lia; try done; specialize (IH us ltac:(lia)).
    - exact (f_equal (cons (Wrote x false)) IH).
    - exact (f_equal (cons Skipped) IH).
  Qed.

  Lemma discard_none us entries e w after :
    length entries <= length us ->
    reclaim model us (trace (length us) entries) e w after <-> after = w.
  Proof.
    revert entries. induction us as [|u us IH]; intros [|[x|] entries] Hle;
      simpl in Hle; try lia; try done.
    - rewrite /trace /=. apply skip_reclaim.
    - apply (IH entries). lia.
    - apply (IH entries). lia.
  Qed.

  Lemma finish_objects n entries status :
    finished (trace n entries) status = pad n (Report entries status : report O E).
  Proof.
    rewrite /trace /finished /pad /= fmap_app skipped. f_equal. f_equal.
    induction entries as [|[x|] entries IH]; first done.
    all: rewrite !fmap_cons IH; by destruct status.
  Qed.

  Lemma object_schedule us plan w r after :
    length (writes plan) <= length us ->
    scheduled model (raise args) us plan w r after <->
      exists out, ParseArgs.complete args plan w out after /\ r = pad (length us) out.
  Proof.
    intros Hlen. rewrite /scheduled.
    have Hstep := object_steps (select (mask (writes plan)) us) (inputs (writes plan)) w.
    have Hle := input_bound us _ Hlen.
    split.
    - intros (ps & seen & ready & out & failed & Hrun & Hs & Hc & ->).
      apply (Hstep _ _ _ Hle) in Hrun as [-> [-> ->]].
      rewrite (restore_objects _ _ Hlen) in Hc *.
      rewrite finish_objects. have Heq : after = failed.
      { destruct out as [[]|e]; first done.
        exact (proj1 (discard_none us _ e failed after Hlen) Hc). }
      subst failed. exists (Report (writes plan) out). split; last done.
      split; first done. by destruct (status plan) as [[]|why].
    - intros ([entries out] & [Heq Hdone] & ->). simpl in Heq. subst entries.
      exists (trace (length (select (mask (writes plan)) us)) (Some <$> inputs (writes plan))),
        (Returned tt),w,out,after.
      split; first by apply (Hstep _ _ _ Hle).
      rewrite (restore_objects _ _ Hlen) finish_objects. split.
      + by destruct (status plan) as [[]|why].
      + split; last done. destruct out as [[]|e]; first done.
        exact (proj2 (discard_none us _ e after after Hlen) eq_refl).
  Qed.

  Theorem keyword_equiv p names arg dictionary w r after :
    length names = arity p ->
    ParseSparse.parse kw model p (repeat tt (arity p)) names arg dictionary w r after <->
      exists out, parse_keywords kw p names arg dictionary w out after /\ r = pad (arity p) out.
  Proof.
    intros Hnames. split.
    - intros (s & (fault & Hf & ->) & Hrun).
      apply object_schedule in Hrun as (out & Hdone & ->).
      + exists out. rewrite repeat_length. split; last done. by exists fault.
      + rewrite repeat_length -Hnames. apply result_bound.
    - intros (out & (fault & Hf & Hdone) & ->).
      exists (result kw p names arg dictionary w fault). split; first by exists fault.
      apply object_schedule.
      + rewrite repeat_length -Hnames. apply result_bound.
      + exists out. by rewrite repeat_length.
  Qed.
End Objects.
