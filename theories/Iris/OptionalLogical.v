From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OptionalCheck.
From SnakeEyes.Iris Require Import Contract Argument Methods Loan OperatorPhase Publication
  Reference LengthConversion StorageRead OptionalObject OptionalPublication OptionalExport
  OptionalCheck Realization RealizePublication.

(* Exercise the same null test, error probe and release as an ABI
   classifier with logical identities as the handle representation.
   Both an error and a miss are published as None. *)
Section Logical.
  Context {Σ : gFunctors} {W O E X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable drop : binding Σ O unit.
  Local Notation denotes := (@eq (option O)).
  Local Notation owns := (logical_handle hold).

  Definition test (v : option O) b : iProp Σ := ⌜present v = b⌝%I.
  Definition indicator (b expected : bool) : iProp Σ := ⌜b = expected⌝%I.
  Definition probe : binding Σ unit bool :=
    storage_read (λ err w, runtime w err) (λ err _, Some (present err)).
  Definition dispose := optional_binding drop identity_binding.

  Lemma test_ok : ⊢ test_spec denotes owns test.
  Proof.
    iIntros "!>" (obj v) "Hv". iSplit; last done.
    destruct obj; last by iDestruct "Hv" as %->.
    iDestruct "Hv" as (x ->) "_". done.
  Qed.

  Lemma probe_ok : ⊢ indicator_spec runtime indicator probe.
  Proof.
    iIntros "!>" (w err) "Hw". iExists err,w,(present err).
    iFrame "Hw". iSplit; first done. iIntros "Hw". by iFrame.
  Qed.

  Lemma dispose_ok :
    drop_value_spec runtime hold release drop -∗ release_spec runtime denotes owns release dispose.
  Proof.
    iIntros "#Hdrop !>" (v [obj|] w err) "Hv Hw".
    - iDestruct "Hv" as (p ->) "[-> Hx]". by iApply ("Hdrop" with "Hx Hw").
    - iDestruct "Hv" as %->. iExists w. by iFrame.
  Qed.

  Variable action : X -> effect W (option O) E.
  Variable entry : binding Σ X (api_result (option O) E).
  Definition exported := optional_export identity_binding entry
    (optional_publisher None publish_logical).
  Definition checked := checked_optional test indicator dispose probe exported.

  Lemma realize_checked_entry :
    realizable entry -> realizable drop -> realizable checked.
  Proof.
    intros Hentry Hdrop. apply realize_checked.
    - apply realize_export; [apply realize_identity|done|apply realize_optional,realize_logical].
    - intros [x|] Φ; [exact (Hdrop x Φ)|apply realize_identity].
    - apply realize_storage_read.
  Qed.

  Theorem run_checked_entry x w :
    loan_operation runtime borrow (accepted_ref hold) action entry -∗
    drop_value_spec runtime hold release drop -∗ borrow x -∗ runtime w None -∗
    run checked x (status_post runtime (logical_handle borrow) release action x x w).
  Proof.
    iIntros "Hentry Hdrop Hx Hw".
    iApply (run_checked runtime (logical_handle borrow) denotes owns release action
      test indicator dispose probe exported x x w with "[Hentry] [Hdrop] [] [] [Hx] Hw").
    - iApply (publish_optional_loan runtime (logical_handle borrow) borrow hold
        denotes owns action _ entry _ with "[] Hentry []").
      + iApply logical_loan.
      + iApply (publish_optional _ _ _ _ _ _ eq_refl with "[]"). iApply logical_publication.
    - by iApply dispose_ok.
    - iApply probe_ok.
    - iApply test_ok.
    - by iFrame.
  Qed.
End Logical.
