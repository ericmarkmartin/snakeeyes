From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnFailure RequiredRead DiscardThen
  ModuleEvaluation.
From SnakeEyes.Iris Require Import Contract Argument Methods OperatorPhase ResultLoan Loan
  LoanProjection LengthConversion OnFailure RequiredRead DiscardThen Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  evaluate_code : binding Σ (O * O) (api_result O E);
  handle_failure : binding Σ (O * E) E;
  lookup_module : binding Σ O (api_result (option O) E);
  no_module : binding Σ O (api_result O E);
  drop : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _ _.
Arguments evaluate_code {Σ O E} _.
Arguments handle_failure {Σ O E} _.
Arguments lookup_module {Σ O E} _.
Arguments no_module {Σ O E} _.
Arguments drop {Σ O E} _.

Section Evaluate.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation pair := (together hold hold).
  Local Notation input := (together hold pair).
  Local Notation key := (@fst O (O * O)).
  Local Notation args := (@snd O (O * O)).
  Local Notation call := (evaluate_code b).
  Local Notation handle := (handle_failure b).
  Local Notation probe := (lookup_module b).
  Local Notation error := (no_module b).
  Local Notation dec := (drop b).

  Definition primitives :=
    (loan_operation runtime pair hold (evaluate p) call ∗
     handler_spec runtime hold (remove p) handle ∗
     loan_operation runtime hold (accepted_ref hold) (read p) probe ∗
     loan_operation runtime hold hold (λ name,reject (missing p name)) error ∗
     drop_value_spec runtime hold (release p) dec)%I.
  Definition realized :=
    realizable call ∧ realizable handle ∧ realizable probe ∧ realizable error ∧ realizable dec.

  Definition protected_eval := protected (focus key handle) (reindex_binding call args).
  Definition refresh := RequiredRead.entry probe error.
  Definition entry := DiscardThen.entry key protected_eval dec refresh.

  (* Loan the single dictionary occurrence as globals for evaluation.
     The locals default to that same object. The handler and final
     lookup both borrow the name, on disjoint control-flow paths. *)
  Theorem implement :
    primitives -∗ loan_operation runtime input hold (execute p) entry.
  Proof.
    iIntros "(#Hrun & #Hhandle & #Hread & #Hmiss & #Hdrop)".
    iApply (DiscardThen.implement runtime input hold hold hold key protected_eval dec refresh
      (λ a,on_failure (evaluate p (args a)) (remove p (key a))) (release p)
      (λ k,required (read p k) (missing p k)) with "[] Hdrop []").
    - iIntros (a) "[$ Hrest]". iIntros "$". by iFrame.
    - iApply (implement_failure runtime input hold (λ a,remove p (key a)) (focus key handle)
        (λ a,evaluate p (args a)) (reindex_binding call args)).
      + iApply (loan_project runtime input pair hold args (evaluate p) call with "Hrun").
        iIntros (a) "[Hkey $]". iIntros "$". by iFrame.
      + iApply (loan_handler runtime input hold key (remove p) handle with "Hhandle").
        iIntros (a) "[$ Hrest]". iIntros "$". by iFrame.
    - by iApply (RequiredRead.implement runtime hold hold probe error (read p)
        (missing p) with "Hread Hmiss").
  Qed.

  Lemma realize : realized -> realizable entry.
  Proof.
    intros (Hcall & Hhandle & Hprobe & Herr & Hdrop).
    apply DiscardThen.realize; [|done|by apply RequiredRead.realize].
    apply realize_failure; by apply realize_reindex.
  Qed.
End Evaluate.
