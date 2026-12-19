From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation ExtendedStages.
From SnakeEyes.Iris Require Import Contract Loan OperatorPhase Publication OptionalPublication
  OptionalExport EncodedResult ExtendedInputs ExtendedBinding.
From SnakeEyes.CAPI Require Import Binding Reference Evaluation ExtendedBinding ExtendedLoans.

Section Service.
  Context `{!refinedcG Σ} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable p : profile W A O E.
  Variable valid : W -> request O -> Prop.
  Variable resolve : binding Σ loc O.
  Variable optional : binding Σ loc (option O).
  Variable runner : binding Σ (request O) (api_result (option O) E).
  Variable give : binding Σ (api_result O E) val.
  Local Notation incoming := (extended_input receiver).
  Local Notation argument := (receive incoming).
  Local Notation output := (optional_ref owned).
  Local Notation publisher := (optional_publisher (val_of_loc NULL_loc) give).

  Definition assembled := optional_export (ExtendedLoans.entry resolve optional) runner publisher.

  (* Only admissible calls are exported. The implementation must justify
     the three counts, argument loads, service call and result publication
     with the very loans supplied by this particular caller. *)
  Definition links (api : loc) : iProp Σ :=
    (□ ∀ a x s Φ, ⌜valid s x⌝ -∗ argument a x -∗ runtime s None -∗
       (argument a x -∗ runtime s None -∗ run assembled a Φ) -∗
       WP call_extended api a {{ Φ }})%I.

  Definition contract := spec runtime incoming output p valid assembled.

  Theorem implement_with_input (input : O -> iProp Σ) :
    loan_spec runtime receiver input resolve -∗
    loan_spec runtime (live_argument receiver) (accepted_ref input) optional -∗
    loan_operation runtime (resources input) (accepted_ref hold) (evaluate p) runner -∗
    publication_spec runtime hold pointer_value owned give -∗ contract.
  Proof.
    iIntros "Hhandle Hoptional Hrun Hgive".
    iApply (ExtendedBinding.publish p runtime incoming (resources input) hold pointer_value
      owned valid (ExtendedLoans.entry resolve optional) runner publisher
      with "[Hhandle Hoptional] Hrun [Hgive]").
    - by iApply (ExtendedLoans.implement with "Hhandle Hoptional").
    - iApply (publish_optional with "Hgive"). apply val_to_of_loc.
  Qed.

  Theorem implement :
    loan_spec runtime receiver hold resolve -∗
    loan_spec runtime (live_argument receiver) (accepted_ref hold) optional -∗
    loan_operation runtime (resources hold) (accepted_ref hold) (evaluate p) runner -∗
    publication_spec runtime hold pointer_value owned give -∗ contract.
  Proof. exact (implement_with_input hold). Qed.

  Theorem run_entry a x s :
    valid s x -> contract -∗ argument a x -∗ runtime s None -∗
    run assembled a (λ v,argument a x ∗ ∃ out t,⌜evaluate p x s out t⌝ ∗
      output (encode_result id None out).1 v ∗ runtime t (pending out))%I.
  Proof.
    intros Hv. rewrite /contract /spec guarded_equiv.
    iIntros "#H Ha Hw". by iApply ("H" with "[//] Ha Hw").
  Qed.

  Theorem bind api : contract -∗ links api -∗ compact_extended runtime receiver owned p valid api.
  Proof.
    iIntros "#H #Hlink". rewrite /compact_extended /spec guarded_equiv.
    iIntros "!>" (a x s Hv) "Ha Hw".
    iApply ("Hlink" $! a x s _ with "[//] Ha Hw").
    iIntros "Ha Hw". by iApply (run_entry a x s Hv with "H Ha Hw").
  Qed.
End Service.
