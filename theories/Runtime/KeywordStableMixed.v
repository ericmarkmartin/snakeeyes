From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords
  ParseUnits ParseSchedule ParseSparse KeywordCode KeywordStable KeywordScan KeywordSchedule.

(* Recover the preplanned sparse parser by running the mixed interpreter
   over the stable cursor. Invalid container diagnostics are also tasks.
   Every permitted lookup failure index remains available, including on
   paths where an earlier conversion prevents the lookup altogether. *)
Section Stable.
  Context {W O A Y E : Type}.
  Variable kw : keyword_model W O E.
  Variable m : unit_model W O A Y E.
  Local Notation parser := (parser_ops kw).
  Local Notation tuple := (contents (arrays parser) TuplePayload).
  Local Notation fault := (option nat).
  Local Notation config := (code O * cursor (O:=O))%type.

  Definition setup p names arg dict w (index : fault) : config :=
    match arg ≫= tuple w with
    | None => (Error (Problem NeedTuple),([],index))
    | Some xs =>
        match match dict with None => Some [] | Some d => dictionary kw w d end with
        | None => (Error (Problem NeedDictionary),([],index))
        | Some entries =>
            (compile p names xs (length entries),(entries,index))
        end
    end.

  Lemma setup_plan p names arg dict w index :
    let q := setup p names arg dict w index in
    report_of q.1 q.2 = plan kw p names arg dict w index.
  Proof.
    rewrite /setup /plan /result.
    destruct (arg ≫= tuple w) as [xs|]; last done.
    destruct (match dict with None => Some [] | Some d => dictionary kw w d end)
      as [entries|]; last done. apply stable_exact.
  Qed.

  Lemma setup_bound p names arg dict w index :
    space (setup p names arg dict w index).1 <= length names.
  Proof.
    rewrite /setup. destruct (arg ≫= tuple w); last by simpl; lia.
    destruct (match dict with None => Some [] | Some d => dictionary kw w d end);
      [apply enough|simpl;lia].
  Qed.

  Definition machine := controls (O:=O) (raise parser).
  Definition parsed p us names arg dict w r after :=
    exists index last, permitted kw w index /\
      let q := setup p names arg dict w index in
      parse (lifted m) machine q.1 us (w,q.2) r (after,last).

  Theorem parse_exact p us names arg dict w r after :
    length names = length us ->
    parsed p us names arg dict w r after <->
    ParseSparse.parse kw m p us names arg dict w r after.
  Proof.
    intros Hlen.
    have Hspace index : space (setup p names arg dict w index).1 <= length us.
    { rewrite -Hlen. apply setup_bound. }
    split.
    - intros (index & last & Hindex & H).
      exists (plan kw p names arg dict w index). split; first by exists index.
      rewrite -(setup_plan p names arg dict w index).
      apply scheduled_exact; [apply Hspace|by exists last].
    - intros (s & (index & Hindex & ->) & H).
      rewrite -(setup_plan p names arg dict w index) in H.
      apply (scheduled_exact _ _ _ _ _ _ _ _ (Hspace index)) in H as (last & H).
      by exists index,last.
  Qed.

  Variable permit : A -> O -> W -> Prop.
  Definition secure p us names arg dict w :=
    forall index, permitted kw w index ->
      let q := setup p names arg dict w index in
      safe (lifted m) machine (allowed permit) q.1 us (w,q.2).

  Theorem safe_equiv p us names arg dict w :
    secure p us names arg dict w <-> ParseSparse.safe kw m permit p us names arg dict w.
  Proof.
    split.
    - intros H s (index & Hindex & ->).
      rewrite -(setup_plan p names arg dict w index).
      apply (safe_exact m (raise parser) permit). by apply H.
    - intros H index Hindex.
      apply (safe_exact m (raise parser) permit). rewrite setup_plan.
      apply H. by exists index.
  Qed.

  Definition valid p us bytes names arg dict w :=
    format_ok m p us bytes names /\
    (match dict with None => True | Some d => stable_lookup kw w d end) /\
    secure p us names arg dict w.

  Theorem valid_exact p us bytes names arg dict w :
    valid p us bytes names arg dict w <->
    ParseSparse.valid kw m permit p us bytes names arg dict w.
  Proof. by rewrite /valid /ParseSparse.valid safe_equiv. Qed.

  Lemma enough_units p us bytes names arg dict w index :
    valid p us bytes names arg dict w ->
    space (setup p names arg dict w index).1 <= length us.
  Proof.
    intros ((Hlen & _ & [Hnames _] & _) & _ & _).
    rewrite -Hlen -Hnames. apply setup_bound.
  Qed.
End Stable.
