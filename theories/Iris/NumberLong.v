From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Conversion Integral IndexedInteger
  IndexedResult IntegralMethods NumberLong.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan ObjectCall
  RootedOperation RootedTest Publication Consumption Realization UnaryRefinement.
Require SnakeEyes.Iris.Conversion.

Section Dispatch.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation value := (binding Σ O (api_result O E)).
  Local Notation borrowed := (rooted_operation runtime hold).
  Variable exact has_int has_index : binding Σ O bool.
  Variable retain int index fallback : value.

  Definition long_entry :=
    branch exact retain (branch has_int int (branch has_index index fallback)).

  Lemma realize_long :
    realizable exact -> realizable has_int -> realizable has_index ->
    realizable retain -> realizable int -> realizable index -> realizable fallback ->
    realizable long_entry.
  Proof.
    intros He Hi Hj Hr Hcall Hindex Hother.
    apply realize_branch; try done. apply realize_branch; try done. by apply realize_branch.
  Qed.

  Definition observes flag := rooted_test runtime hold (λ w x, flags p w x flag).

  (* Classification is a pure read. Each selected worker has its own
     reentrant effects and retains the argument loan until return. *)
  Theorem implement_long other :
    observes ExactInt exact -∗ observes HasInt has_int -∗ observes HasIndex has_index -∗
    borrowed succeed retain -∗ borrowed (int_method p) int -∗
    borrowed (public_index (indices p)) index -∗ borrowed other fallback -∗
    borrowed (number_long p other) long_entry.
  Proof.
    iIntros "#He #Hi #Hj #Hretain #Hint #Hindex #Hother".
    iPoseProof (choose_operation runtime hold hold (λ w x, flags p w x HasIndex)
      (public_index (indices p)) other with "Hj Hindex Hother") as "#Htail".
    iPoseProof (choose_operation runtime hold hold (λ w x, flags p w x HasInt)
      (int_method p) _ with "Hi Hint Htail") as "#Hmethods".
    by iApply (choose_operation runtime hold hold (λ w x, flags p w x ExactInt)
      succeed _ with "He Hretain Hmethods").
  Qed.
End Dispatch.

Section Interface.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable p : integral_methods W O E.
  Variable other : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation m := (indices p).

  Definition long_spec := unary_spec runtime receiver (number_long p other).

  Lemma project_long_spec old entry :
    exact_flags p -> acquired_payload m -> preserves_copy m ->
    (forall x w, projects_long p other old x w) ->
    long_spec entry -∗ Iris.Conversion.conversion_spec old runtime receiver AsLong entry.
  Proof.
    intros Hflag Ha Hcopy Hproject. apply unary_refines.
    intros x w. by apply project_long.
  Qed.

  Lemma run_long_as old entry h x w :
    exact_flags p -> acquired_payload m -> preserves_copy m -> projects_long p other old x w ->
    long_spec entry -∗ receiver h x -∗ runtime w None -∗
    run entry h (unary_post runtime receiver (convert_call old AsLong) h x w).
  Proof.
    intros Hflag Ha Hcopy Hproject.
    exact (run_unary_as runtime receiver (number_long p other) (convert_call old AsLong)
      entry h x w (project_long p other old x w Hflag Ha Hcopy Hproject)).
  Qed.

  Context {V A : Type}.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option A -> Prop.
  Variable owns : A -> O -> iProp Σ.
  Variable publish : binding Σ (api_result O E) V.

  Theorem publish_long resolve entry :
    loan_spec runtime receiver hold resolve -∗ publication_spec runtime hold denotes owns publish -∗
    rooted_operation runtime hold (number_long p other) entry -∗
    long_spec (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof. apply (publish_loan runtime receiver hold hold). Qed.
End Interface.
