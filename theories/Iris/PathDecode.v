From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text PathDecode.
From SnakeEyes.Iris Require Import Contract Argument Effects Loan LoanProjection
  OperatorPhase ResultLoan ScalarLoan LengthConversion Indicator ScopedCall QuietEffect
  Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  convert : binding Σ text (api_result O E);
  resolve : binding Σ unit (api_result O E);
  request : binding Σ (O * O) (api_result O E);
  reset : binding Σ unit unit;
  drop : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _ _.
Arguments convert {Σ O E} _.
Arguments resolve {Σ O E} _.
Arguments request {Σ O E} _.
Arguments reset {Σ O E} _.
Arguments drop {Σ O E} _.

Section Paths.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation payload := (accepted_ref bytes).
  Local Notation output := (accepted_ref hold).
  Local Notation pair := (together hold hold).
  Local Notation inputs := (together payload output).
  Local Notation get := (resolve b).
  Local Notation call := (request b).
  Local Notation dec := (drop b).

  Definition primitives :=
    (loan_operation runtime bytes hold (filesystem p) (convert b) ∗
     loan_operation runtime scalar hold (λ _ : unit,external p) get ∗
     loan_operation runtime pair hold (infer p) call ∗
     clear_spec runtime (clear p) (reset b) ∗
     drop_value_spec runtime hold (release p) dec)%I.

  Definition realized := realizable (convert b) ∧ realizable get ∧ realizable call ∧
    realizable (reset b) ∧ realizable dec.

  Definition direct := optional_binding (present (convert b)) (pure_binding (λ _,None)).
  Definition asked := ScopedCall.entry (reindex_binding get (λ _ : O,tt)) call dec.
  Definition inferred := QuietEffect.entry asked (reset b).
  Definition source_call := dependent_binding (λ a : option text * option O,
    match a.1,a.2 with
    | None,Some c => reindex_binding inferred (λ _,c)
    | _,_ => reindex_binding direct fst
    end).

  Lemma direct_ok : primitives -∗ loan_operation runtime payload output (decode p) direct.
  Proof.
    iIntros "[#Hconvert _] !>" ([raw|] w) "Ha Hw".
    - iApply (present_ok runtime bytes hold (filesystem p) (convert b)
        with "Hconvert Ha Hw").
    - iExists w. by iFrame.
  Qed.

  (* The external occurrence is released with the callback's pending
     error still installed. Only afterwards can inference clear it. *)
  Lemma inferred_ok : primitives -∗ loan_operation runtime hold output (guess p) inferred.
  Proof.
    iIntros "(_ & #Hget & #Hcall & #Hreset & #Hdrop)".
    iApply (QuietEffect.implement runtime hold hold (attempt p) asked (clear p) (reset b)
      with "[] Hreset").
    iApply (ScopedCall.implement runtime hold hold hold (reindex_binding get (λ _ : O,tt))
      call dec (λ _,external p) (λ c x,infer p (c,x)) (release p) with "[] [] Hdrop").
    - iApply (loan_project runtime hold scalar hold (λ _,tt) (λ _,external p)
        get with "Hget"). iIntros (c) "Hc". iSplit; first done. by iIntros "_".
    - iIntros "!>" ([c x] w) "Ha Hw". by iApply ("Hcall" with "Ha Hw").
  Qed.

  Theorem source_ok :
    primitives -∗ loan_operation runtime inputs output (source p) source_call.
  Proof.
    iIntros "#H".
    iPoseProof (direct_ok with "H") as "#Hdirect".
    iPoseProof (inferred_ok with "H") as "#Hinfer".
    iPoseProof (loan_project runtime inputs payload output fst (decode p) direct
      with "Hdirect") as "#Hpath".
    { iIntros (a) "[$ Hc]". iIntros "$". by iFrame. }
    iIntros "!>" ([[raw|] [c|]] w) "Ha Hw".
    - by iApply ("Hpath" with "Ha Hw").
    - by iApply ("Hpath" with "Ha Hw").
    - iDestruct "Ha" as "[Hp Hc]".
      iApply (run_effect_wand with "(Hinfer Hc Hw)"). iIntros (out t _) "[Hc Hr]". by iFrame.
    - by iApply ("Hpath" with "Ha Hw").
  Qed.

  Lemma realize_direct : realized -> realizable direct.
  Proof.
    intros [Hread _] [x|] Φ; first exact (realize_present _ Hread x Φ).
    iIntros "H". by iExists (Returned None).
  Qed.

  Lemma realize_source : realized -> realizable source_call.
  Proof.
    intros Hok. have Hd := realize_direct Hok.
    destruct Hok as (_ & Hget & Hcall & Hreset & Hdrop).
    have Hi : realizable inferred.
    { apply QuietEffect.realize; last done. apply ScopedCall.realize;
        [by apply realize_reindex|done|done]. }
    intros [[raw|] [c|]] Φ.
    - exact (Hd (Some raw) Φ).
    - exact (Hd (Some raw) Φ).
    - exact (Hi c Φ).
    - exact (Hd None Φ).
  Qed.
End Paths.
