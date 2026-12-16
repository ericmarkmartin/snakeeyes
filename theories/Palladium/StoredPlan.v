From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEval Block
  Flow FlowCompiler StatementRaise CatchDecision NestedCatch StoredBlock StoredRelease
  StoredExecution StoredForward StoredScan StoredSelect StoredRequirements.

Section Preparation.
  Context `{EqDecision Name, Countable Id}.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Context {Q : Type}.
  Variable probe : rhs_prediction Q Id.
  Variable state : Q.
  Variable xs : list Id.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation lexical := (lower_routine (Flow.from_block b) xs).
  Local Notation compact := (lower_suite table names (length xs) (store_block omit b)).

  (* Eligibility is independent of whether the caller has the requested
     owners. Nothing here allocates a root or extends a lifetime. *)
  Definition candidate_layout :=
    match lexical,compact with
    | Some _, Some code => option_map (pair code) (pass_report probe code xs 0 state)
    | _, _ => None
    end.

  Lemma candidate_distinct code reqs :
    candidate_layout = Some (code,reqs) ->
    NoDup reqs ∧ is_Some lexical ∧ compact = Some code ∧
    pass_report probe code xs 0 state = Some reqs.
  Proof.
    unfold candidate_layout. destruct lexical as [program|]; last done.
    destruct compact as [cs|]; last done.
    destruct (pass_report _ _ _ _ _) as [ys|] eqn:Hreq; last done.
    intros [= <- <-]. split; first by eapply reported_distinct.
    split; first by exists program. done.
  Qed.

  Theorem candidate_iff pins code :
    choose_storage b omit probe pins xs state = Some (StoreSlots code) <->
    ∃ reqs, candidate_layout = Some (code,reqs) ∧ covered_by pins reqs.
  Proof.
    unfold choose_storage, candidate_layout.
    destruct lexical as [program|]; last naive_solver.
    destruct compact as [cs|]; last naive_solver.
    pose proof (reported_exact probe pins cs xs 0 state) as Hboth.
    destruct (scan_pass _ _ _ _ _ _) eqn:Hscan.
    - destruct (proj1 Hboth eq_refl) as (ys & Hreq & Hcov). rewrite Hreq. simpl. naive_solver.
    - destruct (pass_report _ _ _ _ _) as [ys|]; simpl; naive_solver.
  Qed.

  (* Minimality here is with respect to this check. A more precise
     alias analysis or a different release theorem may need less. *)
  Corollary candidate_minimal code reqs :
    candidate_layout = Some (code,reqs) ->
    choose_storage b omit probe reqs xs state = Some (StoreSlots code) ∧
    ∀ pins, choose_storage b omit probe pins xs state = Some (StoreSlots code) ->
      covered_by pins reqs.
  Proof.
    intros Hreq. split.
    - apply candidate_iff. exists reqs. split; [done|by intros x Hx].
    - intros pins. rewrite candidate_iff Hreq. by intros (ys & [= <-] & Hcov).
  Qed.
End Preparation.

Section Static.
  Context `{EqDecision Name, Countable Id}.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable xs : list Id.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation lexical := (lower_routine (Flow.from_block b) xs).
  Local Notation compact := (lower_suite table names (length xs) (store_block omit b)).

  Definition prepare_slots := candidate_layout b omit (static_probe entries table) tt xs.

  Lemma requested_pins code reqs :
    prepare_slots = Some (code,reqs) ->
    NoDup reqs ∧ is_Some lexical ∧ compact = Some code ∧
    release_needs entries table code xs 0 = Some reqs.
  Proof. apply candidate_distinct. Qed.

  Theorem prepared_iff pins code :
    select_storage b omit entries pins xs = Some (StoreSlots code) <->
    ∃ reqs, prepare_slots = Some (code,reqs) ∧ covered_by pins reqs.
  Proof. apply candidate_iff. Qed.

  Corollary prepared_minimal code reqs :
    prepare_slots = Some (code,reqs) ->
    select_storage b omit entries reqs xs = Some (StoreSlots code) ∧
    ∀ pins, select_storage b omit entries pins xs = Some (StoreSlots code) ->
      covered_by pins reqs.
  Proof. apply candidate_minimal. Qed.
End Static.
