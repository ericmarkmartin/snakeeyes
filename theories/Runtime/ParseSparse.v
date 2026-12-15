From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords
  ParseUnits ParseSchedule.

(* The keyword scanner provides a sparse prefix and a possible
   diagnostic. The conversion machine runs that prefix in order and
   constructs the diagnostic only if no conversion has raised. *)
Section Keywords.
  Context {W O A Y E : Type}.
  Variable kw : keyword_model W O E.
  Variable m : unit_model W O A Y E.
  Local Notation parser := (parser_ops kw).
  Local Notation tuple := (contents (arrays parser) TuplePayload).

  Definition body p us :=
    flat_map (spelling m) (take (required p) us) ++
    (if Nat.eqb (optional p + keyword_only p) 0 then [] else [124%Z]) ++
    flat_map (spelling m) (take (optional p) (drop (required p) us)) ++
    (if Nat.eqb (keyword_only p) 0 then [] else [36%Z]) ++
    flat_map (spelling m) (drop (positional p) us).

  Definition format_ok p us bytes names :=
    arity p = length us /\ length us <= 8 /\
    signature p names /\ matches_body (body p us) bytes.

  Definition plan p names arg dictionary w fault :=
    result kw p names arg dictionary w fault.

  Definition feasible p names arg dictionary w s :=
    exists fault, permitted kw w fault /\ s = plan p names arg dictionary w fault.

  Definition safe permit p us names arg dictionary w :=
    forall s, feasible p names arg dictionary w s -> schedule_safe m us permit s w.

  Definition valid permit p us bytes names arg dictionary w :=
    format_ok p us bytes names /\
    (match dictionary with None => True | Some d => stable_lookup kw w d end) /\
    safe permit p us names arg dictionary w.

  Definition parse p us names arg dictionary w r after :=
    exists s, feasible p names arg dictionary w s /\
      scheduled m (raise parser) us s w r after.

  Lemma ready_length p us bytes names arg dictionary w s :
    format_ok p us bytes names -> feasible p names arg dictionary w s ->
    length (writes s) <= length us.
  Proof.
    intros (Hlen & _ & [Hnames _] & _) (fault & _ & ->).
    rewrite -Hlen -Hnames. apply result_bound.
  Qed.

  Lemma output_count p us bytes names arg dictionary w r after :
    format_ok p us bytes names -> parse p us names arg dictionary w r after ->
    length (outputs r) = length us.
  Proof.
    intros Hok (s & Hs & Hrun).
    apply (scheduled_length m (raise parser) us s w r after); last done.
    exact (ready_length _ _ _ _ _ _ _ _ Hok Hs).
  Qed.

  Lemma unrestricted p us names arg dictionary w :
    safe (λ _ _ _, True) p us names arg dictionary w.
  Proof. intros s _. apply unrestricted_scan. Qed.

  Lemma infallible w p us names arg dictionary r after :
    (forall k, ~lookup_can_fail kw w k) ->
    parse p us names arg dictionary w r after <->
    scheduled m (raise parser) us (plan p names arg dictionary w None) w r after.
  Proof.
    intros Hinf. split.
    - intros (s & ([k|] & Hk & ->) & H); last done. by exfalso; apply (Hinf k).
    - intros H. eexists. split; last exact H. by exists None.
  Qed.

  Theorem positional p us names t xs w r after :
    length names = arity p -> required p <= length xs <= ParseArgs.positional p ->
    tuple w t = Some xs ->
    parse p us names (Some t) None w r after <-> convert_all m us xs w r after.
  Proof.
    intros Hnames Hlen Htuple.
    have Hplan fault : plan p names (Some t) None w fault = accepted xs.
    { rewrite /plan /result.
      have H : (Some t ≫= tuple w) = Some xs by done.
      rewrite H. by apply no_keywords. }
    split.
    - intros (s & (fault & _ & ->) & H). by rewrite Hplan dense in H.
    - intros H. exists (accepted xs). split; last by apply dense. exists None. by rewrite Hplan.
  Qed.
End Keywords.
