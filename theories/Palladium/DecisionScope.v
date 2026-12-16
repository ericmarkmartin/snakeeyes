From Stdlib Require Import Bool PeanoNat Lia.
From iris.program_logic Require Import language adequacy.
From SnakeEyes.Palladium Require Import Language Lockstep Budget Bounds Scope Decision.

Fixpoint check_decision {Label F} (locals registers : nat) (tree : decision Label F) :=
  match tree with
  | ThenRun body => check_scope locals registers body
  | IfObject _ i yes no => Nat.ltb i locals &&
      check_decision locals registers yes && check_decision locals registers no
  end.

Fixpoint decision_depth {Label F} (tree : decision Label F) : nat :=
  match tree with
  | ThenRun body => depth body
  | IfObject _ _ yes no => S (Nat.max (decision_depth yes) (decision_depth no))
  end.

Definition decision_left {Id Label F} (p : decision_process Id Label F) :=
  match p with
  | Deciding _ _ test i yes no => decision_depth (IfObject test i yes no)
  | Executing body => remaining body
  end.

Definition decision_scoped {Id Label F} (p : decision_process Id Label F) :=
  match p with
  | Deciding xs zs test i yes no =>
      check_decision (length xs) (length zs) (IfObject test i yes no) = true
  | Executing body => scoped body
  end.

Lemma check_entry {Id Label F} (xs : list Id) zs (tree : decision Label F) :
  decision_scoped (enter xs zs tree) <->
  check_decision (length xs) (length zs) tree = true.
Proof. by destruct tree. Qed.

Lemma count_entry {Id Label F} (xs : list Id) zs (tree : decision Label F) :
  decision_left (enter xs zs tree) = decision_depth tree.
Proof. by destruct tree. Qed.

Section Checks.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Local Notation lang := (decision_machine m ask).

  Lemma scoped_step p σ q τ :
    decision_step m ask p σ q τ -> decision_scoped p -> decision_scoped q.
  Proof.
    intros Hstep. destruct Hstep; last by apply (scope_step m _ _ _ _ H).
    simpl. rewrite !andb_true_iff. intros [[_ Hyes] Hno].
    destruct r as [[|]|e]; [by apply check_entry|by apply check_entry|done].
  Qed.

  Lemma check_preserved p σ ρ :
    decision_scoped p -> rtc (erased_step (Λ := lang)) ([p],σ) ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ decision_scoped q.
  Proof.
    intros Hok. revert ρ. apply rtc_ind_r.
    - by exists p, σ.
    - intros middle final _ [κ Hstep] (q & τ & -> & Hq).
      apply (sequential_step (decision_sequence m ask)) in Hstep as (r & υ & -> & _ & Hnext).
      exists r, υ. split; first done. by eapply scoped_step.
  Qed.

  Definition decision_ready (p : decision_process Id Label F) (σ : machine_state W Id) :=
    match p with
    | Deciding xs _ test i _ _ => σ.2 = None ∧
        ∀ x, xs !! i = Some x -> ∃ r after, ask test x σ.1 r after
    | Executing body => runtime_ready m body σ
    end.

  Theorem checked_decision p σ :
    decision_scoped p -> (not_stuck (Λ := lang) p σ <-> decision_ready p σ).
  Proof.
    destruct p as [xs zs test i yes no|body]; intros Hcheck.
    - simpl in Hcheck. rewrite !andb_true_iff Nat.ltb_lt -lookup_lt_is_Some in Hcheck.
      destruct Hcheck as [[[x Hx] _] _]. destruct σ as [w err]. split.
      + intros [[v Hv]|(κ & q & τ & forks & _ & _ & Hstep)]; first done.
        inversion Hstep; subst. split; first done. intros y Hy.
        lazymatch goal with
        | Harg : xs !! i = Some ?z, Hcall : ask test ?z _ _ _ |- _ =>
          assert (y = z) by congruence; subst y; by do 2 eexists
        end.
      + intros [He Hr]. simpl in He. subst err. destruct (Hr _ Hx) as (r & after & Ha).
        right. exists [], (decided xs zs yes no r), (after,Effects.pending r), [].
        split; first done. split; first done. by eapply AskStep.
    - change (not_stuck (Λ := lang) (Executing body) σ <-> runtime_ready m body σ).
      have Hin := scoped_operands _ Hcheck.
      suff : not_stuck (Λ := lang) (Executing body) σ <->
          not_stuck (Λ := palladium m) body σ by rewrite not_stuck_iff; tauto.
      split; intros [Hv|(κ & q & τ & forks & _ & _ & Hstep)]; try by left.
      + apply executing_step in Hstep as (next & -> & Hnext).
        by right; exists [], next, τ, [].
      + right. exists [], (Executing q), τ, []. split; first done.
        split; first done. by constructor.
  Qed.

  Lemma tests_counted : counted lang decision_left.
  Proof.
    intros p σ κ q τ forks [-> [-> Hstep]]. split; first done. split; first done.
    destruct Hstep; last by eapply transition_decreases.
    destruct r as [[|]|e]; simpl; rewrite ?count_entry; lia.
  Qed.

  (* Every safe prefix extends to a return or a pending error. The
     bound counts completed instructions, with one step per test. *)
  Theorem complete_decision p σ φ n κ ρ :
    adequate (Λ := lang) NotStuck p σ φ -> nsteps (Λ := lang) n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= decision_left p ∧
      nsteps (Λ := lang) k ρ [] ([decision_value v],υ) ∧ φ v υ.
  Proof. apply (counted_completion lang decision_left tests_counted). Qed.
End Checks.
