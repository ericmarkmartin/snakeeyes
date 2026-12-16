From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Construction
  SequenceStorage SequenceProducts TupleView BuilderProfile TuplePack Packing BuildValue
  ObjectBuild GraphArguments ArgumentChoice BuildParse SnapshotRetirement.

Section Placement.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Local Notation heap := sequence_heap.
  Local Notation fresh := fresh_sequence.
  Local Notation ops := (builder_effects policy).
  Local Notation make := (assembled policy).
  Local Notation header := (fresh_header ops TuplePayload).
  Implicit Types (w : sequence_world Id) (items : list Id).

  (* Each successful stage overwrites the same previously unused key.
     Recover the exact final state even when given just the relational
     builder specification and the chosen result identity. *)
  Lemma assembled_unique empty items w after :
    items ≠ [] ->
    pack (storage_packing ops empty) items w (Returned (fresh w)) after ->
    after = make items w.
  Proof.
    destruct items as [|x xs]; first done.
    intros _ (ready & (mid & Hcreate & Hfill & _) & (h & ys & Hpub & ->) & _).
    inversion Hcreate as [t z Hn Halloc| |]; subst.
    destruct Halloc as [_ [_ ->]].
    destruct Hfill as (h' & prev & Hprev & _ & _ & ->).
    rewrite /put_payload /= lookup_insert_eq in Hprev. inversion Hprev; subst.
    rewrite /put_payload /= !insert_insert_eq lookup_insert_eq in Hpub.
    injection Hpub as <- Heq. apply (f_equal initialized) in Heq.
    change (initialized (Some <$> (x :: xs)) = initialized (Some <$> ys)) in Heq.
    rewrite !initialized_full in Heq. by injection Heq as <-.
  Qed.

  Lemma assembled_once items w :
    make items w = put_payload w (fresh w) header (Published TuplePayload items).
  Proof. by rewrite /assembled /filled /slots /new_slots !put_again. Qed.

  Definition released w :=
    SequenceWorld (<[fresh w := None]> (heap w)) (payloads w).

  Lemma retire_exact items w :
    consistent w -> retire (make items w) (fresh w) = released w.
  Proof.
    intros Hc.
    have Habs : payloads w !! fresh w = None.
    { destruct (payloads w !! fresh w) as [[h phase]|] eqn:Hp; last done.
      have Hobj := Hc _ _ _ Hp. by rewrite /object_at fresh_sequence_absent in Hobj. }
    rewrite assembled_once /retire /released /put_payload /= insert_insert_eq.
    f_equal. apply map_eq. intros y.
    destruct (decide (fresh w = y)) as [<-|Hne].
    - by rewrite lookup_delete_eq Habs.
    - by rewrite lookup_delete_ne // lookup_insert_ne.
  Qed.

  Lemma preserved w x d :
    object_at (heap w) x d -> object_at (heap (released w)) x d.
  Proof.
    intros Hx. have Hne : fresh w ≠ x.
    { intros <-. by rewrite /object_at fresh_sequence_absent in Hx. }
    by rewrite /object_at /released /= lookup_insert_ne.
  Qed.

  Lemma new_id w : fresh (released w) ≠ fresh w.
  Proof.
    intros Heq. have Habs : heap (released w) !! fresh (released w) = None
      by apply fresh_sequence_absent.
    rewrite Heq /released /= lookup_insert_eq in Habs. done.
  Qed.
End Placement.

(* The eager profile only applies to nonempty groups. With an empty
   group the builder returns its cached tuple. Unconditionally retiring
   the result would invalidate that cache. *)
Section Operation.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Variable empty none system typ : Id.
  Variable allow : bool.
  Local Notation fault := (build_fault policy AllocationFailed).
  Local Notation make := (assembled policy).
  Local Notation build := (execution policy empty none ExplicitTuple).
  Local Notation hold := (choose (arguments system typ) allow).
  Local Notation parse := (answer system typ allow).
  Implicit Types (args : list (ownership * Id)) (items : list Id) (w : sequence_world Id).

  Definition selected items : api_result Id Id :=
    match items with [x] => Returned x | _ => Raised typ end.

  Definition eager args : effect (sequence_world Id) Id Id :=
    λ w out after, args ≠ [] ∧
      chain (build args)
        (λ t, cleanup (λ obj _ mid last, last = retire mid obj) t
          (read_only sequence_heap (hold t))) w out after.

  Definition verdict items := if over_budget policy items then Raised fault else selected items.
  Definition finish items w := if over_budget policy items then w else released w.

  Lemma parsed items w :
    items ≠ [] ->
    parse (fresh_sequence w) (sequence_heap (make items w)) = selected items.
  Proof.
    intros Hne. rewrite /answer /decision installed.
    by destruct items as [|x [|y rest]].
  Qed.

  Definition stored items w old :=
    match selected items with
    | Returned x => Some x
    | Raised _ => initial allow (fresh_sequence w) old
    end.

  Definition local items w old :=
    if over_budget policy items then old else stored items w old.

  Lemma parsed_word items w old :
    items ≠ [] ->
    result_word system typ allow (fresh_sequence w) (sequence_heap (make items w)) old =
      stored items w old.
  Proof. intros Hne. by rewrite /result_word parsed. Qed.

  Lemma packed_first args w :
    args ≠ [] -> over_budget policy args.*2 = false ->
    effect_at (build args) w (Returned (fresh_sequence w)) (make args.*2 w).
  Proof.
    intros Hne Hbudget out after. unfold execution.
    change (prediction policy empty none ExplicitTuple args w) with
      (predict policy empty args.*2 w).
    destruct args.*2 as [|x xs] eqn:Hxs; last by rewrite /predict Hbudget.
    by destruct args.
  Qed.

  Lemma failed_first args w :
    args ≠ [] -> over_budget policy args.*2 = true ->
    effect_at (build args) w (Raised fault) w.
  Proof.
    intros Hne Hbudget out after. unfold execution.
    change (prediction policy empty none ExplicitTuple args w) with
      (predict policy empty args.*2 w).
    destruct args.*2 as [|x xs] eqn:Hxs; last by rewrite /predict Hbudget.
    by destruct args.
  Qed.

  Theorem eager_exact args w :
    args ≠ [] -> consistent w ->
    effect_at (eager args) w (verdict args.*2) (finish args.*2 w).
  Proof.
    intros Hne Hc out after. unfold eager, verdict, finish.
    have Hguard : ∀ P : Prop, (args ≠ [] ∧ P) ↔ P by tauto.
    rewrite Hguard.
    destruct (over_budget policy args.*2) eqn:Hsize.
    - eapply chain_error_at. by apply failed_first.
    - eapply chain_success_at; first exact (packed_first args w Hne Hsize).
      have Hitems : args.*2 ≠ [] by destruct args.
      rewrite -(parsed args.*2 w Hitems).
      eapply cleanup_at; first apply read_only_at, choice_exact.
      intros last. by rewrite retire_exact.
  Qed.
End Operation.
