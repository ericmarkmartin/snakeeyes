From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RequiredRead.
From SnakeEyes.Iris Require Import Contract Methods Effects Reference OperatorPhase
  Publication Loan OptionalObject OptionalPublication OptionalExport OptionalLogical
  RequiredResult EncodedResult StorageRead Realization RealizePublication.

(* Publish both kinds of null as the same value. A separate read of
   the indicator decides whether to preserve or report the error. *)
Section Wrapper.
  Context {Σ : gFunctors} {W X O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable action : X -> effect W (option O) E.
  Variable missing : W -> E -> W -> Prop.
  Variable first : binding Σ X (api_result (option O) E).
  Variable report : binding Σ unit (option O).
  Local Notation owns := (logical_handle hold).
  Local Notation denotes := (@eq (option O)).
  Local Notation call := (OptionalLogical.exported first).
  Local Notation supplied := (report_spec report runtime denotes missing).
  Local Notation base := (loan_operation runtime borrow (accepted_ref hold) action first).

  Definition checked :=
    RequiredResult.checked test indicator (probe runtime) report call.

  Lemma realize : realizable first -> realizable report -> realizable checked.
  Proof.
    intros Hfirst Hreport. apply realize_loan.
    - apply realize_export; [apply realize_identity|done|apply realize_optional,realize_logical].
    - apply realize_finish; [apply realize_storage_read|done].
  Qed.

  Theorem run_checked_entry x w :
    base -∗ supplied -∗ borrow x -∗ runtime w None -∗
    run checked x (λ v,borrow x ∗ owned_post runtime denotes owns
      (required (action x) missing w) v).
  Proof.
    iIntros "#Hfirst #Hreport Ha Hw".
    iApply (run_checked test indicator (probe runtime) report runtime denotes owns
      missing (action x) call (borrow x) x w with "[] [] Hreport [Ha Hw]").
    - iApply test_ok.
    - iApply probe_ok.
    - iPoseProof (publish_optional_loan runtime (logical_handle borrow) borrow hold
        denotes owns action _ first (optional_publisher None publish_logical)
        with "[] Hfirst []") as "#H".
      + iApply logical_loan.
      + iApply publish_optional; first done. iApply logical_publication.
      + iPoseProof ("H" $! x x w with "[Ha] Hw") as "Hrun"; first by iFrame.
        iApply (run_wand with "Hrun"). by iIntros (v) "[[_ $] $]".
  Qed.

  (* Recover the logical result while retaining any new occurrence.
     Keeping only the equality here prevents the decoder from consuming
     the root needed by the caller. *)
  Definition returned (out : api_result O E) (v : option O) : iProp Σ :=
    ⌜v = (encode_result Some None out).1⌝%I.
  Definition entry := logical returned checked.

  Lemma realize_entry : realizable first -> realizable report -> realizable entry.
  Proof. intros Hfirst Hr. apply EncodedResult.realize. by apply realize. Qed.

  Theorem implement : base -∗ supplied -∗
    loan_operation runtime borrow hold (λ x,required (action x) missing) entry.
  Proof.
    iIntros "#Hfirst #Hreport !>" (x w) "Ha Hw".
    iPoseProof (run_checked_entry x w with "Hfirst Hreport Ha Hw") as "H".
    iApply (run_wand checked with "H"). iIntros (v) "[Ha H]".
    iDestruct "H" as (out t Hstep) "H". iExists out. destruct out as [y|e].
    - iDestruct "H" as "[Hv Hw]". iDestruct "Hv" as (p ->) "[-> Hy]".
      iSplit; first done.
      iExists t. by iFrame.
    - iDestruct "H" as "[-> Hw]". iSplit; first done. iExists t. by iFrame.
  Qed.
End Wrapper.
