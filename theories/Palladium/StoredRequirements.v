From Stdlib Require Import Bool ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame StatementSlots Statements
  StatementAssign NestedCatch StoredRelease StoredForward StoredScan.

(* Report the pins a caller would need for this choice of slots.
   This is a set of lifetime obligations, not a trace of releases.
   A fresh slot is counted once when overwritten or on the way out. *)
Section Requirements.
  Context `{Countable Id}.
  Context {Q : Type}.
  Variable probe : rhs_prediction Q Id.

  Fixpoint collect_requirements (code : Suite.code) (xs : list Id) (n : nat) (q : Q) : option (list Id) :=
    match code with
    | Suite.Leaf (Stmt.Finish _) => Some (take n xs)
    | Suite.Evaluate ops place rest =>
        match probe q xs ops with
        | Forwarding.Impossible => Some (take n xs)
        | Forwarding.Known (ObjectValue v,next) =>
            let update := LocalStore.update place v xs in
            option_map (app update.2) (collect_requirements rest update.1 (fresh_width place n) next)
        | _ => None
        end
    | _ => None
    end.

  Definition pass_report code xs n q := option_map remove_dups (collect_requirements code xs n q).

  Lemma reported_distinct code xs n q reqs :
    pass_report code xs n q = Some reqs -> NoDup reqs.
  Proof.
    unfold pass_report. destruct (collect_requirements code xs n q); last done.
    intros [= <-]. apply NoDup_remove_dups.
  Qed.

  Variable pins : list Id.

  (* In particular, these premises also cover the old prefix in case
     the very next expression raises instead of writing the new value. *)
  Lemma coverage_backwards place v xs n :
    let update := LocalStore.update place v xs in
    covered_by pins update.2 ->
    covered_by pins (take (fresh_width place n) update.1) ->
    covered_by pins (take n xs).
  Proof.
    destruct place as [|[i|]]; first done.
    - cbn [LocalStore.update write_back fresh_width]. destruct (xs !! i) as [y|] eqn:Hi; last done.
      intros Hbefore Hafter x Hx. apply list_elem_of_lookup in Hx as [j Hj].
      apply lookup_take_Some in Hj as [Hj Hbound]. destruct (decide (i = j)) as [<-|Hne].
      + rewrite Hi in Hj. injection Hj as <-. by apply Hbefore; left.
      + apply Hafter. apply list_elem_of_lookup. exists j. apply lookup_take_Some.
        by rewrite list_lookup_insert_ne.
    - cbn [LocalStore.update fresh_width]. intros _ Hafter x Hx. by apply Hafter; right.
  Qed.

  Lemma covered_both xs ys :
    covered_by pins (xs ++ ys) <-> covered_by pins xs ∧ covered_by pins ys.
  Proof. unfold covered_by. set_solver. Qed.

  Local Notation scan := (scan_pass pins probe).
  Lemma pass_needs code xs n q :
    scan code xs n q = true <-> ∃ reqs, collect_requirements code xs n q = Some reqs ∧ covered_by pins reqs.
  Proof.
    induction code as [simple| | | |ops place rest IH] in xs,n,q |- *;
      cbn [scan_pass collect_requirements]; try by rewrite andb_false_r; naive_solver.
    - destruct simple; try by rewrite andb_false_r; naive_solver.
      rewrite andb_true_r in_pins_correct. naive_solver.
    - destruct (probe q xs ops) as [[[v|z] next]| |];
        try by rewrite andb_false_r; naive_solver.
      + pose (update := LocalStore.update place v xs).
        have Hr := IH update.1 (fresh_width place n) next.
        rewrite !andb_true_iff !in_pins_correct Hr.
        split.
        * intros [_ [Hd (ys & Hreq & Ht)]]. rewrite Hreq.
          eexists. split; first done. by apply covered_both.
        * intros (reqs & Hreq & Hcov).
          destruct (collect_requirements rest _ _ _) as [ys|]; last done. injection Hreq as <-.
          apply covered_both in Hcov as [Hd Hys].
          have Hscan := proj2 Hr (ex_intro _ ys (conj eq_refl Hys)).
          split; first exact (coverage_backwards place v xs n Hd (pass_prefix _ _ _ _ _ _ Hscan)).
          split; first done. by exists ys.
      + rewrite andb_true_r in_pins_correct. naive_solver.
  Qed.

  Theorem reported_exact code xs n q :
    scan code xs n q = true <->
      ∃ reqs, pass_report code xs n q = Some reqs ∧ covered_by pins reqs.
  Proof.
    rewrite pass_needs /pass_report. destruct (collect_requirements _ _ _ _) as [ys|]; last naive_solver.
    have Hcov : covered_by pins (remove_dups ys) <-> covered_by pins ys.
    { unfold covered_by. by setoid_rewrite elem_of_remove_dups. }
    simpl. naive_solver.
  Qed.
End Requirements.

Section Static.
  Context `{Countable Id}.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable table : pools Id.
  Local Notation probe := (static_probe entries table).

  Definition needs code xs n := collect_requirements probe code xs n tt.
  Definition release_needs code xs n := pass_report probe code xs n tt.

  Lemma needs_distinct code xs n reqs :
    release_needs code xs n = Some reqs -> NoDup reqs.
  Proof. apply reported_distinct. Qed.

  Variable pins : list Id.
  Local Notation scan := (scan_drops entries table pins).
  Lemma scanned_needs code xs n :
    scan code xs n = true <-> ∃ reqs, needs code xs n = Some reqs ∧ covered_by pins reqs.
  Proof. apply pass_needs. Qed.

  Theorem needs_exact code xs n :
    scan code xs n = true <->
      ∃ reqs, release_needs code xs n = Some reqs ∧ covered_by pins reqs.
  Proof. apply reported_exact. Qed.
End Static.
