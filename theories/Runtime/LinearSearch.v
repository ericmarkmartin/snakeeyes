From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Number Calls Mutation
  SequenceStorage IdentityTable ProbeOrder HashProbe TableLookup SetInsertion SetRemoval
  SetStorage SetPrefix SetChoice LinearSet.

Section Search.
  Context `{Countable Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Variables target negative empty_error : Id.
  Local Notation m := (probes common negative).
  Local Notation state := (set_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation good := (valid common target).
  Implicit Types (w : state) (x key resident : Id) (h : hash) (xs tail : list (option Id)).

  Definition hit h resident key := (Z.eqb (hash_Z common) (hash_Z h) && identity_key resident key)%bool.

  Fixpoint scan h key i tail saved : option set_slot :=
    match tail with
    | [] => Some (place i saved)
    | None :: rest => scan h key (S i) rest (Some (Z.of_nat i))
    | Some resident :: rest =>
        if hit h resident key then None else scan h key (S i) rest saved
    end.

  Definition found key (slot : option set_slot) :=
    match slot with None => Some (key,key) | Some _ => None end.

  Lemma scan_common key i xs saved : scan common key i xs saved = choose key i xs saved.
  Proof.
    revert i saved. induction xs as [|[resident|] xs IH]; intros; simpl; try done.
    rewrite /hit Z.eqb_refl /= /identity_key. by case_bool_decide.
  Qed.

  Local Notation lookup x key h i := (probe_step m SetTable x key h i).
  Local Notation explore x key h i saved := (insertion_step m x key h (i,saved)).

  Lemma resident_step w x key h xs i saved resident :
    layout common (table w x) xs -> xs !! i = Some (Some resident) ->
    effect_at (lookup x key h i) w
      (Returned (if hit h resident key then inr (Some (key,key)) else inl (S i))) w /\
    effect_at (explore x key h i saved) w
      (Returned (if hit h resident key then inr None else inl (S i,saved))) w.
  Proof.
    intros [Hidx [Hrow _]] Hi. specialize (Hidx i). specialize (Hrow i).
    rewrite Hi /= in Hidx. rewrite Hi /= in Hrow.
    have Hplan : plan m SetTable x key h i w =
      if Z.eqb (hash_Z common) (hash_Z h) then
        if identity_key resident key then Immediate (inr (Some (resident,resident)))
        else CompareResident (token (table w x)) i resident
      else Immediate (inl (S i)).
    { rewrite /plan /= Hidx Hrow /inspect_entry /= /identity_key.
      by case_bool_decide; destruct (Z.eqb (hash_Z common) (hash_Z h)). }
    rewrite /hit. destruct (Z.eqb (hash_Z common) (hash_Z h)) eqn:Hhash; last first.
    { split; first by apply immediate_at.
      apply SetInsertion.direct_at. rewrite /inspect_slot /= Hidx. by rewrite Hplan. }
    destruct (identity_key resident key) eqn:Heq.
    - apply bool_decide_eq_true in Heq. subst resident. split; first by apply immediate_at.
      apply SetInsertion.direct_at. rewrite /inspect_slot /= Hidx. by rewrite Hplan.
    - have Hcmp := equality_at negative w resident key. rewrite Heq in Hcmp.
      have Hcurrent : current_entry m SetTable x w (token (table w x)) i resident =
        Some (HashEntry resident (hash_Z common) (Some resident)).
      { apply current_exact. by rewrite /= Hrow. }
      have Hinspect : inspect_slot m x key h (i,saved) w =
        Compare (token (table w x)) i resident.
      { rewrite /inspect_slot /= Hidx. by rewrite Hplan. }
      split.
      + have Hstep := compared_at m SetTable x key h i w _ _ _ false w w Hplan Hcmp ltac:(by intros).
        by rewrite /HashProbe.resume Hcurrent in Hstep.
      + have Hstep := compare_at m x key h (i,saved) w _ _ _ false w w Hinspect Hcmp ltac:(by intros).
        by rewrite /review Hcurrent in Hstep.
  Qed.

  Lemma final_steps w x key h xs i saved :
    layout common (table w x) xs -> position xs i [] saved ->
    effect_at (lookup x key h i) w (Returned (inr None)) w /\
    effect_at (explore x key h i saved) w (Returned (inr (Some (place i saved)))) w.
  Proof.
    intros [Hidx _] Hpos. have Hi := finish_at _ _ _ Hpos.
    have Hempty : bucket_index (table w x) (Z.of_nat i) = EmptyBucket.
    { by rewrite Hidx (lookup_ge_None_2 xs i ltac:(lia)). }
    split.
    - apply immediate_at. by rewrite /plan /= Hempty.
    - apply SetInsertion.direct_at. rewrite /inspect_slot /= Hempty /vacancy /=.
      destruct saved as [j|]; last done.
      destruct (proj2 (proj2 Hpos)) as [Hposj Hj].
      by rewrite -{1}(Z2Nat.id j Hposj) Hidx Hj.
  Qed.

  Lemma scan_at w x key h xs i tail saved :
    layout common (table w x) xs -> position xs i tail saved ->
    effect_at (probe m SetTable x key h i) w (Returned (found key (scan h key i tail saved))) w /\
    effect_at (iterate (insertion_step m x key h) (i,saved)) w
      (Returned (scan h key i tail saved)) w.
  Proof.
    intros Hl. revert i saved. induction tail as [|[resident|] tail IH]; intros i saved Hpos.
    - destruct (final_steps _ _ key h _ _ _ Hl Hpos) as [Hp Hi].
      split; intros out after.
      + by rewrite (probe_at _ _ _ _ _ _ _ _ _ Hp).
      + by rewrite (iterate_at _ _ _ _ _ Hi).
    - destruct (resident_step _ _ key h _ _ saved _ Hl (peek _ _ _ _ _ Hpos)) as [Hp Hi].
      rewrite /scan -/scan. destruct (hit h resident key) eqn:Hhit.
      + split; intros out after.
        * by rewrite (probe_at _ _ _ _ _ _ _ _ _ Hp).
        * by rewrite (iterate_at _ _ _ _ _ Hi).
      + destruct (IH _ _ (advance_at _ _ _ _ _ Hpos)) as [Hlookup Hsearch].
        split; intros out after.
        * rewrite (probe_at _ _ _ _ _ _ _ _ _ Hp). apply Hlookup.
        * rewrite (iterate_at _ _ _ _ _ Hi). apply Hsearch.
    - have Hbucket : bucket_index (table w x) (Z.of_nat i) = DeletedBucket.
      { by rewrite (proj1 Hl) (peek _ _ _ _ _ Hpos). }
      have Hp : effect_at (lookup x key h i) w (Returned (inl (S i))) w.
      { apply immediate_at. by rewrite /plan /= Hbucket. }
      have Hi : effect_at (explore x key h i saved) w (Returned (inl (S i,Some (Z.of_nat i)))) w.
      { apply SetInsertion.direct_at. by rewrite /inspect_slot /= Hbucket. }
      destruct (IH _ _ (advance_at _ _ _ _ _ Hpos)) as [Hlookup Hsearch].
      split; intros out after.
      + rewrite (probe_at _ _ _ _ _ _ _ _ _ Hp). apply Hlookup.
      + rewrite (iterate_at _ _ _ _ _ Hi). apply Hsearch.
  Qed.

  Definition choice w x key h := scan h key 0 (view (table w x)) None.

  Lemma known_at w x key h :
    good w x ->
    effect_at (known_hash m SetTable x key h) w (Returned (found key (choice w x key h))) w.
  Proof.
    intros [_ [_ [xs [Hl [Hcap _]]]]].
    rewrite /choice (view_layout _ _ _ Hl ltac:(unfold fits; lia)).
    exact (proj1 (scan_at _ _ _ _ _ _ _ _ Hl (begin_at _))).
  Qed.

  Lemma choose_at w x key h :
    good w x ->
    effect_at (search m x key h) w (Returned (choice w x key h)) w.
  Proof.
    intros [_ [_ [xs [Hl [Hcap _]]]]].
    rewrite /choice (view_layout _ _ _ Hl ltac:(unfold fits; lia)).
    exact (proj2 (scan_at _ _ _ _ _ _ _ _ Hl (begin_at _))).
  Qed.

  Lemma choice_member w x key :
    good w x -> (choice w x key common = None <-> key ∈ members (table w x)).
  Proof.
    intros [_ [_ [xs [Hl [Hcap _]]]]]. have Hfit : fits (table w x) xs by unfold fits; lia.
    by rewrite /choice (view_layout _ _ _ Hl Hfit) scan_common choose_member
      (members_layout _ _ _ Hl Hfit).
  Qed.

  Lemma choice_slot w x key slot xs :
    valid_prefix common (table w x) xs -> choice w x key common = Some slot ->
    destination xs slot /\ key ∉ occupied xs.
  Proof.
    intros [Hl [Hcap _]]. rewrite /choice (view_layout _ _ _ Hl ltac:(unfold fits; lia)) scan_common.
    apply slot_chosen.
  Qed.

  Lemma lookup_at w x key :
    good w x ->
    effect_at (table_lookup m SetTable x key) w
      (Returned (if bool_decide (key ∈ members (table w x)) then Some (key,key) else None)) w.
  Proof.
    intros Hx. apply (chain_success_at _ _ common _ w); first by intros.
    have Hknown := known_at w x key common Hx.
    have Hiff := choice_member w x key Hx.
    case_bool_decide as Hmem.
    - by rewrite (proj2 Hiff Hmem) in Hknown.
    - by destruct (choice w x key common); [done|exfalso; apply Hmem; apply Hiff].
  Qed.

  Lemma resident_at_key w x key :
    good w x ->
    effect_at (resident_lookup m SetTable x key) w
      (Returned (if bool_decide (key ∈ members (table w x)) then Some key else None)) w.
  Proof.
    intros Hx. have Hlookup := lookup_at w x key Hx.
    have Hproject := projected_at m SetTable fst _ _ _ _ _ Hlookup.
    by destruct (bool_decide (key ∈ members (table w x))).
  Qed.

  Local Notation implementation := (model common target negative empty_error).

  Lemma contains_at w x key :
    good w x ->
    effect_at (key_call implementation (ContainsKey SetTable) x key) w
      (Returned (bool_decide (key ∈ members (table w x)))) w.
  Proof.
    intros Hx out after.
    etransitivity; first exact (contains_exact m implementation SetTable x key w out after).
    rewrite /contains (chain_at _ _ _ _ _ (resident_at_key w x key Hx)).
    by case_bool_decide.
  Qed.
End Search.
