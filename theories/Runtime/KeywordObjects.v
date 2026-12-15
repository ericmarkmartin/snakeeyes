From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits
  ParseSimple ParseObjects ParseSchedule ParseSparse ParseObjectSchedule.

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
