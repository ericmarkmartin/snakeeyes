From Stdlib Require Import Bool ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Palladium Require Import Sequences Analysis DecisionAnalysis TruthPredict Select.

(* Every candidate pairs a returned identity with facts about the
   tested receiver. The receiver can be different from the returned
   object. Two branches may return the same identity with different
   facts, so a candidate list need not be a finite map. *)
Record selection (Id : Type) := Selection {
  candidate_results : list (Id * facts);
  test_failure : bool
}.
Arguments Selection {Id} _ _.
Arguments candidate_results {Id} _.
Arguments test_failure {Id} _.

Section Report.
  Context {Id : Type}.
  Implicit Types (x y v : Id) (p : prediction facts) (r : selection Id).

  Definition selected_identity how x y (b : bool) :=
    if b then (operands how x y).1 else (operands how x y).2.
  Definition selected_path how x y p b :=
    match chosen p b with
    | Some info => [(selected_identity how x y b,info)]
    | None => []
    end.
  Definition selected_paths how x y p :=
    Selection (selected_path how x y p true ++ selected_path how x y p false) (when_error p).

  Definition infer_selection mode limit family method how x y info :=
    selected_paths how x y <$> predict_truth mode limit family method tt 0 info.

  Lemma path_exact how x y p b v info :
    (v,info) ∈ selected_path how x y p b <->
      chosen p b = Some info ∧ v = selected_identity how x y b.
  Proof.
    rewrite /selected_path. destruct (chosen p b).
    - rewrite list_elem_of_singleton. naive_solver.
    - rewrite elem_of_nil. naive_solver.
  Qed.

  Lemma candidate_exact how x y p v info :
    (v,info) ∈ candidate_results (selected_paths how x y p) <->
    ∃ b, chosen p b = Some info ∧ v = selected_identity how x y b.
  Proof.
    rewrite /selected_paths /= elem_of_app !path_exact.
    split; [intros [H|H]; [by exists true|by exists false]|by intros [[] H]; [left|right]].
  Qed.

  Context `{!EqDecision Id}.

  Definition always_returns r v :=
    negb (test_failure r) && forallb (λ pair, bool_decide (pair.1 = v)) (candidate_results r).

  (* A conditional fact. On receiving [v], what do we know of
     the original receiver's payload count? Every matching path
     must agree, including paths where both operands alias. *)
  Definition count_on_return r v n :=
    forallb (λ pair, if bool_decide (pair.1 = v)
       then bool_decide (stored_count pair.2 = Some n) else true) (candidate_results r).

  Lemma identity_inferred r v z info :
    always_returns r v = true -> (z,info) ∈ candidate_results r -> z = v.
  Proof.
    rewrite /always_returns andb_true_iff forallb_forall.
    intros [_ H] Hz. apply list_elem_of_In in Hz. specialize (H (z,info) Hz).
    exact (bool_decide_eq_true_1 _ H).
  Qed.

  Lemma count_inferred r v n info :
    count_on_return r v n = true -> (v,info) ∈ candidate_results r -> stored_count info = Some n.
  Proof.
    rewrite /count_on_return forallb_forall.
    intros H Hv. apply list_elem_of_In in Hv. specialize (H (v,info) Hv).
    by rewrite /= bool_decide_true // bool_decide_eq_true in H.
  Qed.
End Report.
