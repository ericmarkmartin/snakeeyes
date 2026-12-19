From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ExtendedStages ExtendedProgram.
From SnakeEyes.Iris Require Import Contract Ownership RegisteredReply ExtendedInputs
  ExtendedBinding ExtendedCoverage ExtendedShared ExtendedProgram OptionalExport
  OptionalPublication OptionalObject EncodedResult.
From SnakeEyes.CAPI Require Import Binding Reference HandleTable HandleLoan HandleDrop
  Evaluation RequiredResult ExtendedLoans ExtendedExport ExtendedTable CheckFrame ExtendedFraction.

Section Storage.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {S A : Type}
    `{!ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Variable loans : list Id.
  Local Notation ordinary := (registered γ pool η).
  Local Notation state := (protected γ pool η loans).
  Local Notation model := (Runtime.ExtendedProgram.counted c).
  Local Notation adapter := (ExtendedTable.entry c pool γ η tab).
  Local Notation read := (read_pointer tab).
  Local Notation opt := (HandleLoan.optional tab).
  Local Notation give := (publish_pointer tab).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation receiver := (at_pointer tab (member loans)).
  Local Notation caller q := (ExtendedFraction.input q receiver).

  (* The provider gets the caller's three fractions and uses the same
     adapter independently of their values. A contract returning only
     some positive permissions would not suffice for a write afterwards. *)
  Definition links valid api : iProp Σ :=
    (□ ∀ q a x s Φ, ⌜valid s x⌝ -∗ caller q a x -∗ state s None -∗
       (caller q a x -∗ state s None -∗ Contract.run adapter a Φ) -∗
       WP call_extended api a {{ Φ }})%I.

  Lemma forget valid api :
    links valid api -∗ ExtendedExport.links state receiver valid read opt
      (ExtendedProgram.entry c pool γ η) give api.
  Proof.
    iIntros "#H !>" (a x s Φ Hv) "Ha Hw Hk".
    iEval (rewrite /ExtendedBinding.receive (exact_input tab (member loans) a x)) in "Ha".
    iDestruct "Ha" as (q) "Ha".
    iApply ("H" with "[//] Ha Hw"). iIntros "Ha Hw". iApply ("Hk" with "[Ha] Hw").
    rewrite /ExtendedBinding.receive (exact_input tab (member loans) a x). by iExists q.
  Qed.

  Theorem implement q :
    supported c pool -> checkable tab γ ordinary -∗
    optional_spec state (caller q) pointer_value owned (evaluate model) adapter.
  Proof.
    iIntros (Hsafe) "Htest".
    iApply (publish_optional_loan state (caller q) (resources (member loans))
      (root γ) pointer_value owned (evaluate model) (ExtendedLoans.entry read opt)
      (ExtendedProgram.entry c pool γ η)
      (optional_publisher (val_of_loc NULL_loc) give) with "[] [] [Htest]").
    - iApply (ExtendedFraction.loan with "[] []").
      + iApply HandleLoan.resolve.
      + iApply HandleLoan.nullable.
    - iApply (ExtendedShared.implement c pool loans γ η Hsafe).
    - iApply (publish_optional with "[Htest]"); first apply val_to_of_loc.
      iApply HandleLoan.publish. by iApply CheckFrame.pointer.
  Qed.

  Theorem api q valid fn :
    supported c pool -> checkable tab γ ordinary -∗ links valid fn -∗
    optional_entry state owned (caller q) valid (evaluate model) extended_values fn.
  Proof.
    iIntros (Hsafe) "Htest #Hlink".
    iPoseProof (implement q Hsafe with "Htest") as "#H".
    rewrite /optional_entry guarded_equiv.
    iIntros "!>" (a x s Hv) "Ha Hw".
    iApply ("Hlink" $! q a x s _ with "[//] Ha Hw").
    iIntros "Ha Hw". by iApply ("H" with "Ha Hw").
  Qed.
End Storage.
