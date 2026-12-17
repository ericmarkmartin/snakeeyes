From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments ExtendedVector.
From SnakeEyes.Iris Require Import Contract Argument Effects Loan ResultLoan
  OperatorPhase LengthConversion ProductDrop ExtendLoan ScopedCall QuietEffect
  Realization RealizeEffects WithIterator.

Record entries (Σ : gFunctors) (A O E : Type) := Entries {
  new_tuple : binding Σ A (api_result O E);
  install : binding Σ (A * O) (api_result (option nat) E);
  drop : binding Σ O unit;
  deallocate : binding Σ nat unit
}.
Arguments Entries {Σ A O E} _ _ _ _.
Arguments new_tuple {Σ A O E} _.
Arguments install {Σ A O E} _.
Arguments drop {Σ A O E} _.
Arguments deallocate {Σ A O E} _.

Section Ownership.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable p : profile W O E.
  Variable args : A -> vector_args O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable buffer : nat -> iProp Σ.
  Variable b : entries Σ A O E.
  Local Notation caller := (together input hold).
  Local Notation ticket := (accepted_ref buffer).
  Local Notation saved := (together hold ticket).
  Local Notation create_tuple := (λ a,create p (length (vector_keys (args a)))).
  Local Notation arrange := (λ a : A * O,place p (args a.1) a.2).

  (* The storage ticket and the tuple reference are separate. A NULL
     allocation still carries the tuple and carries no free obligation. *)
  Definition primitives :=
    (loan_operation runtime input hold create_tuple (new_tuple b) ∗
     loan_operation runtime caller ticket arrange (install b) ∗
     drop_value_spec runtime hold (release p) (drop b) ∗
     drop_value_spec runtime buffer (free_live p) (deallocate b))%I.

  Definition realized := realizable (new_tuple b) ∧ realizable (install b) ∧
    realizable (drop b) ∧ realizable (deallocate b).
  Definition acquire := ExtendLoan.entry pair (new_tuple b) (install b) (drop b).
  Definition close := both (drop b) (opt (deallocate b)).

  Lemma acquire_ok :
    primitives -∗ loan_operation runtime input saved
      (λ a,ExtendedVector.acquire p (args a)) acquire.
  Proof.
    iIntros "(#Hnew & #Hplace & #Hdrop & _)".
    iApply (ExtendLoan.implement runtime input hold ticket saved pair
      (new_tuple b) (install b) (drop b) create_tuple arrange
      (release p) with "Hnew Hplace Hdrop").
    by iIntros (n cap) "$ $".
  Qed.

  Lemma close_ok : primitives -∗
    drop_value_spec runtime saved (ExtendedVector.close p) close.
  Proof.
    iIntros "(_ & _ & #Hdrop & #Hfree)".
    iApply (drop_both with "Hdrop []"). by iApply (drop_optional with "Hfree").
  Qed.

  Variable use : A -> O -> effect W O E.
  Variable call : binding Σ (A * (O * nat)) (api_result O E).
  Local Notation live := (together input (together hold buffer)).
  Local Notation result := (accepted_ref hold).
  Local Notation apply_fn := (λ a : A * (O * nat),use a.1 a.2.1).

  Definition body := dependent_binding (λ a : A * storage O,
    match a.2.2 with
    | Some n => reindex_binding (QuietEffect.present call) (λ x,(x.1,(x.2.1,n)))
    | None => pure_binding (λ _,None)
    end).
  Definition entry := ScopedCall.entry acquire body close.

  Lemma body_ok :
    loan_operation runtime live hold apply_fn call -∗
    loan_operation runtime (together input saved) result
      (λ a,ExtendedVector.body (use a.1) a.2) body.
  Proof.
    iIntros "#Hcall !>" ([a [name [n|]]] w) "Ha Hw".
    - iPoseProof (present_ok runtime live hold apply_fn call with "Hcall") as "#H".
      by iApply ("H" $! (a,(name,n)) w with "Ha Hw").
    - iExists w. by iFrame.
  Qed.

  Theorem implement : primitives -∗
    loan_operation runtime live hold apply_fn call -∗
    loan_operation runtime input result (λ a,evaluate p (args a) (use a)) entry.
  Proof.
    iIntros "#H #Hcall".
    iApply (ScopedCall.implement runtime input saved result acquire body close
      (λ a,ExtendedVector.acquire p (args a))
      (λ a,ExtendedVector.body (use a)) (ExtendedVector.close p) with "[] [] []").
    - by iApply (acquire_ok with "H").
    - by iApply (body_ok with "Hcall").
    - by iApply (close_ok with "H").
  Qed.

  Theorem realize : realized -> realizable call -> realizable entry.
  Proof.
    intros (Hnew & Hi & Hd & Hf) Huse. apply ScopedCall.realize.
    - by apply ExtendLoan.realize.
    - apply realize_dependent. intros [a [x [n|]]]; last apply realize_pure.
      by apply realize_reindex,realize_present.
    - apply realize_both; first done. by apply realize_opt.
  Qed.
End Ownership.
