From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Evaluation ExtendedStages
  CacheProgram ExtendedProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Loan Publication
  RegisteredReply PrivateReply ExtendedInputs ExtendedProgram ExtendedBinding.
From SnakeEyes.CAPI Require Import Binding Reference Evaluation ExtendedBinding
  HandleTable HandleDrop HandleLoan ExtendedExport.

Section Dispatch.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {S A : Type}
    `{!ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Local Notation runtime := (registered γ pool η).
  Local Notation hidden := (private_roots γ pool η).
  Local Notation hold := (root γ).
  Local Notation receiver := (at_pointer tab hold).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation handler := (ExtendedProgram.entry c pool γ η).
  Local Notation public := (Runtime.ExtendedProgram.public c).
  Local Notation counted := (Runtime.ExtendedProgram.counted c).
  Local Notation read := (read_pointer tab).
  Local Notation optional := (HandleLoan.optional tab).
  Local Notation give := (publish_pointer tab).

  Definition entry := assembled read optional handler give.

  Lemma implement valid :
    supported c pool ->
    ⊢ contract runtime receiver receiver counted valid read optional handler give.
  Proof.
    intros Hsafe.
    iApply (ExtendedExport.implement runtime receiver receiver hold counted valid
      read optional handler give with "[] [] [] []").
    - iApply HandleLoan.resolve.
    - iApply HandleLoan.nullable.
    - iApply (ExtendedProgram.implement c pool _ _ _ Hsafe).
    - iApply publish_spec.
  Qed.

  Lemma tested valid :
    supported c pool -> checkable tab γ runtime -∗
    contract runtime receiver owned counted valid read optional handler give.
  Proof.
    iIntros (Hsafe) "H".
    iApply (ExtendedExport.implement runtime receiver owned hold counted valid
      read optional handler give with "[] [] [] [H]").
    - iApply HandleLoan.resolve.
    - iApply HandleLoan.nullable.
    - iApply (ExtendedProgram.implement c pool _ _ _ Hsafe).
    - by iApply HandleLoan.publish.
  Qed.

  Theorem counted_api valid api :
    supported c pool -> checkable tab γ runtime -∗
    links runtime receiver valid read optional handler give api -∗
    compact_extended runtime receiver owned counted valid api.
  Proof.
    iIntros (Hsafe) "Htest Hlink".
    iApply (ExtendedExport.bind with "[Htest] Hlink"). by iApply tested.
  Qed.

  (* Expose the same assembled binding with private root accounting
     and a caller that needs no subsequent C pointer test. *)
  Theorem public_api valid api :
    supported c pool -> links hidden receiver valid read optional handler give api -∗
    compact_extended hidden receiver receiver public valid api.
  Proof.
    iIntros (Hsafe) "Hlink".
    iApply (ExtendedExport.bind with "[] Hlink").
    iApply (ExtendedExport.implement hidden receiver receiver hold public valid
      read optional handler give with "[] [] [] []").
    - iApply HandleLoan.resolve.
    - iApply HandleLoan.nullable.
    - iApply (ExtendedProgram.hidden c pool _ _ _ Hsafe).
    - iApply publish_spec.
  Qed.
End Dispatch.
