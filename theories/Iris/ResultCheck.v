From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ResultCheck.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan RootedTest
  LengthConversion Realization RealizeEffects ScalarLoan ResultLoan.
Require SnakeEyes.Iris.WithIterator.

Section Checking.
  Context {Σ : gFunctors} {W O E V : Type}.
  Variable p : result_check W O E V.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation payload := (view p).
  Local Notation both := (together hold hold).
  Local Notation validation := (loan_operation runtime both scalar).
  Local Notation raw := (api_result V E).
  Local Notation pair_flag f := (λ w (a : O * O), f p w a.2).

  Variable reject_entry : binding Σ (O * O) raw.
  Variable notify : binding Σ (O * O) (api_result unit E).
  Definition warning_spec := validation (λ a, warn p a.1 a.2) notify.
  Definition invalid_spec := validation (λ a, reject (invalid p a.1 a.2)) reject_entry.

  Definition payload_entry := read_scalar runtime payload.
  Definition warning_entry := dependent_binding (λ a : O * O,
    chain_binding notify (reindex_binding payload_entry (λ _ : unit, a.2))).
  Definition nonexact_entry := branch (inspect runtime (pair_flag present))
    warning_entry reject_entry.
  Definition checked_entry := branch (inspect runtime (pair_flag exact))
    (reindex_binding payload_entry snd) nonexact_entry.
  (* The evidence for this projection is checked in the current world.
     A warning may run before the read. *)
  Lemma run_payload {A : Type} (input : A -> iProp Σ) a tmp w :
    present p w tmp = true -> input a -∗ runtime w None -∗
    run_effect runtime payload_entry tmp (read p tmp) w
      (λ out _, input a ∗ success_refs scalar out).
  Proof.
    iIntros (Hpresent) "Ha Hw". unfold present in Hpresent.
    destruct (payload w tmp) as [d|] eqn:Hd; last done.
    iApply (run_scalar runtime payload w tmp d _ Hd with "Hw").
    iIntros "Hw". iExists w. iFrame. iPureIntro. by exists d.
  Qed.

  Lemma implement_nonexact :
    after_warning p -> warning_spec -∗ invalid_spec -∗
    validation (λ a, nonexact p a.1 a.2) nonexact_entry.
  Proof.
    iIntros (Hstable) "#Hwarn #Hbad !>". iIntros ([x tmp] w) "Hpair Hw".
    iPoseProof (inspect_ok runtime both (pair_flag present)) as "#Hseen".
    iApply (run_branch runtime both (pair_flag present) _ warning_entry reject_entry
      (x,tmp) w _ with "Hseen Hpair Hw").
    iIntros "Hpair Hw". cbn [fst snd]. unfold nonexact.
    destruct (present p w tmp) eqn:Hhas; last by iApply ("Hbad" with "Hpair Hw").
    iApply (run_chain runtime notify (reindex_binding payload_entry (λ _ : unit, tmp))
      (x,tmp) (warn p x tmp) (λ _, read p tmp) w _ _ with "(Hwarn Hpair Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid Hw) "[Hpair _] Hw".
      iApply (run_payload both (x,tmp) tmp mid with "Hpair Hw").
      exact (Hstable _ _ _ _ Hhas Hw).
  Qed.

  Lemma implement_checked :
    exact_payload p -> after_warning p -> warning_spec -∗ invalid_spec -∗
    validation (λ a, checked p a.1 a.2) checked_entry.
  Proof.
    iIntros (Hex Hstable) "#Hwarn #Hbad !>". iIntros ([x tmp] w) "Hpair Hw".
    iPoseProof (inspect_ok runtime both (pair_flag exact)) as "#Hseen".
    iApply (run_branch runtime both (pair_flag exact) _ (reindex_binding payload_entry snd)
      nonexact_entry (x,tmp) w _ with "Hseen Hpair Hw").
    iIntros "Hpair Hw". cbn [fst snd]. unfold checked. destruct (exact p w tmp) eqn:He.
    - by iApply (run_payload both (x,tmp) tmp w (Hex w tmp He) with "Hpair Hw").
    - iPoseProof (implement_nonexact Hstable with "Hwarn Hbad") as "#H".
      by iApply ("H" with "Hpair Hw").
  Qed.

  Variable drop : binding Σ O unit.
  Variable release : O -> option E -> W -> W -> Prop.
  Definition finish_entry := release_entry checked_entry drop.

  Theorem implement_finish :
    exact_payload p -> after_warning p -> warning_spec -∗ invalid_spec -∗
    drop_value_spec runtime hold release drop -∗
    result_service runtime hold hold scalar (finish p release) finish_entry.
  Proof.
    iIntros (Hex Hstable) "Hwarn Hbad Hdrop".
    iApply (release_result runtime hold hold scalar checked_entry drop (checked p) release
      with "[Hwarn Hbad] Hdrop").
    by iApply (implement_checked Hex Hstable with "Hwarn Hbad").
  Qed.

  Lemma realize_nonexact :
    realizable notify -> realizable reject_entry -> realizable nonexact_entry.
  Proof.
    intros Hw Hr. apply realize_branch; [apply realize_inspect| |done].
    apply WithIterator.realize_dependent. intros a.
    apply realize_chain; first done. apply realize_reindex, realize_scalar.
  Qed.

  Lemma realize_checked :
    realizable notify -> realizable reject_entry -> realizable checked_entry.
  Proof.
    intros Hw Hr. apply realize_branch; [apply realize_inspect| |by apply realize_nonexact].
    apply realize_reindex, realize_scalar.
  Qed.

  Lemma realize_finish :
    realizable notify -> realizable reject_entry -> realizable drop -> realizable finish_entry.
  Proof. intros Hw Hr Hd. apply realize_release; last done. by apply realize_checked. Qed.
End Checking.
