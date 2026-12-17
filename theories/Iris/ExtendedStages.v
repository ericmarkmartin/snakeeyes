From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments EvalInvocation
  ExtendedVector ExtendedStages.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanProjection ResultLoan
  LengthConversion OperatorPhase QuietEffect ScopedCall Relinquish Realization
  RealizeEffects WithIterator EvalInvocation ExtendedVector.

Record entries (Σ : gFunctors) (A O E : Type) := Entries {
  convert : binding Σ (request O) (api_result O E);
  locate : binding Σ (request O * O) (api_result O E);
  vectors : ExtendedVector.entries Σ (resolved O) O E;
  functions : EvalInvocation.entries Σ (packet O) A O E
}.
Arguments Entries {Σ A O E} _ _ _ _.
Arguments convert {Σ A O E} _.
Arguments locate {Σ A O E} _.
Arguments vectors {Σ A O E} _.
Arguments functions {Σ A O E} _.

Section Evaluation.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable p : profile W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : request O -> iProp Σ.
  Variable hold builtins : O -> iProp Σ.
  Variable buffer : nat -> iProp Σ.
  Variable activation : A -> iProp Σ.
  Variable b : entries Σ A O E.
  Local Notation values := (Runtime.ExtendedStages.vectors p).
  Local Notation controls := (Runtime.ExtendedStages.functions p).
  Local Notation release := (Runtime.ExtendedVector.release values).
  Local Notation dec := (ExtendedVector.drop (vectors b)).
  Local Notation defaults := (together input hold).
  Local Notation output := (accepted_ref hold).

  Definition prepared := together defaults builtins.
  Definition live := together prepared (together hold buffer).
  Definition frame := together prepared (accepted_ref (together hold buffer)).

  (* Lookup supplies borrowed builtins. The function constructor must
     justify its use after any intervening allocation or fill effects.
     The loan itself promises no stability of the borrowed contents. *)
  Definition primitives :=
    (loan_operation runtime input hold (make p) (convert b) ∗
     loan_operation runtime defaults builtins (find p) (locate b) ∗
     ExtendedVector.primitives values vector_for runtime prepared hold buffer (vectors b) ∗
     EvalInvocation.primitives controls packed runtime frame hold activation
       (functions b))%I.

  Definition realized := realizable (convert b) ∧ realizable (locate b) ∧
    ExtendedVector.realized (vectors b) ∧ EvalInvocation.realized (functions b).

  Definition invoke := EvalInvocation.entry (functions b) dec.
  Definition bare (a : resolved O) : packet O := (a,None).
  Definition named (a : resolved O * (O * nat)) : packet O := (a.1,Some a.2).
  Definition direct := QuietEffect.present (reindex_binding invoke bare).
  Definition indirect := ExtendedVector.entry (vectors b) (reindex_binding invoke named).
  Definition select := dependent_binding (λ a : resolved O,
    match vector_keywords (vector_for a) with
    | [] => direct
    | _ :: _ => indirect
    end).
  Definition use := result_entry (locate b) select.
  Definition entry := ScopedCall.entry (convert b) use dec.

  Local Notation invoke_step := (λ a : packet O,
    EvalInvocation.call controls release (packed a)).

  Lemma drop_ok : primitives -∗ drop_value_spec runtime hold release dec.
  Proof. by iIntros "(_ & _ & (_ & _ & $ & _) & _)". Qed.

  Lemma invoke_ok : primitives -∗ loan_operation runtime frame hold invoke_step invoke.
  Proof.
    iIntros "#H". iPoseProof (drop_ok with "H") as "#Hdrop".
    iDestruct "H" as "(_ & _ & _ & #Hfn)".
    by iApply (EvalInvocation.implement with "Hfn Hdrop").
  Qed.

  Lemma direct_ok : primitives -∗ loan_operation runtime prepared output
    (λ a,Evaluation.present (call p a None)) direct.
  Proof.
    iIntros "#H". iPoseProof (invoke_ok with "H") as "#Hinvoke".
    iApply (present_ok runtime prepared hold (λ a,call p a None)
      (reindex_binding invoke bare)).
    iApply (loan_project runtime prepared frame hold bare invoke_step invoke with "Hinvoke").
    iIntros (a) "Ha". iSplitL "Ha"; first by iFrame. by iIntros "[$ _]".
  Qed.

  Lemma indirect_ok : primitives -∗ loan_operation runtime prepared output
    (λ a,ExtendedVector.evaluate values (vector_for a) (with_names p a)) indirect.
  Proof.
    iIntros "#H". iPoseProof (invoke_ok with "H") as "#Hinvoke".
    iDestruct "H" as "(_ & _ & #Hvec & _)".
    iApply (ExtendedVector.implement values vector_for runtime prepared hold buffer (vectors b)
      (with_names p) (reindex_binding invoke named) with "Hvec []").
    iApply (loan_project runtime live frame hold named invoke_step invoke with "Hinvoke").
    by iIntros (a) "[$ $]"; iIntros "[$ $]".
  Qed.

  Lemma select_ok : primitives -∗ loan_operation runtime prepared output (branch p) select.
  Proof.
    iIntros "#H !>" (a w) "Ha Hw".
    iPoseProof (direct_ok with "H") as "#Hdirect".
    iPoseProof (indirect_ok with "H") as "#Hindirect".
    rewrite /select /dependent_binding /branch /=.
    destruct (vector_keywords (vector_for a)); [by iApply ("Hdirect" with "Ha Hw")|
      by iApply ("Hindirect" with "Ha Hw")].
  Qed.

  Lemma use_ok : primitives -∗ loan_operation runtime defaults output
    (λ a,Runtime.ExtendedStages.use p a.1 a.2) use.
  Proof.
    iIntros "#H". iPoseProof (select_ok with "H") as "#Hselect".
    iDestruct "H" as "(_ & #Hfind & _)".
    iApply (implement_result runtime defaults builtins output (locate b) select
      (find p) (λ a b,branch p (a,b)) with "Hfind []").
    by iApply (relinquish runtime defaults builtins output
      (λ a b,branch p (a,b)) select with "Hselect").
  Qed.

  Theorem implement : primitives -∗
    loan_operation runtime input output (evaluate p) entry.
  Proof.
    iIntros "#H". iPoseProof (use_ok with "H") as "#Huse".
    iPoseProof (drop_ok with "H") as "#Hdrop". iDestruct "H" as "[#Hmake _]".
    by iApply (ScopedCall.implement runtime input hold output (convert b) use dec
      (make p) (Runtime.ExtendedStages.use p) release with "Hmake Huse Hdrop").
  Qed.

  Theorem realize : realized -> realizable entry.
  Proof.
    intros (Hc & Hl & Hv & Hf).
    have Hd : realizable dec by destruct Hv as (_ & _ & Hd & _).
    have Hi : realizable invoke by apply EvalInvocation.realize.
    apply ScopedCall.realize; [done| |done].
    apply realize_result; first done. apply realize_dependent. intros a.
    destruct (vector_keywords (vector_for a)).
    - by apply realize_present,realize_reindex.
    - apply ExtendedVector.realize; first done. by apply realize_reindex.
  Qed.
End Evaluation.
