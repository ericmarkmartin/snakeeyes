From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ExtendedStages ExtendedProgram.
From SnakeEyes.Iris Require Import Contract Ownership RootList ArgumentList
  RegisteredReply ExtendedInputs ExtendedCoverage ExtendedShared ExtendedProgram.
From SnakeEyes.CAPI Require Import HandleTable HandleLoan HandleDrop Evaluation
  ExtendedBinding ExtendedLayout ExtendedExport CheckFrame.

Section Shared.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id} {S A : Type}
    `{!ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Variable loans : list Id.
  Local Notation hold := (root γ).
  Local Notation runtime := (registered γ pool η).
  Local Notation state := (protected γ pool η loans).
  Local Notation handler := (ExtendedProgram.entry c pool γ η).
  Local Notation model := (Runtime.ExtendedProgram.counted c).
  Local Notation read := (read_pointer tab).
  Local Notation optional := (HandleLoan.optional tab).
  Local Notation give := (publish_pointer tab).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation receiver := (at_pointer tab (member loans)).

  Lemma input a x :
    extended_input receiver a x.1 x.2 ⊣⊢
      words tab a x ∗ ⌜covers loans (slots x)⌝.
  Proof. by rewrite layout coverage. Qed.

  (* The membership condition alone gives no liveness evidence.
     The protected root list in the runtime supplies that evidence. *)
  Lemma valid_handles a x s rs err :
    extended_input receiver a x.1 x.2 -∗ state (s,rs) err -∗
    ⌜Forall (live pool) (slots x)⌝.
  Proof.
    rewrite layout. iIntros "[_ Hx] Hw".
    by iApply (live_slots γ pool η loans x s rs err with "Hx Hw").
  Qed.

  Definition realizes valid api :=
    links state receiver valid read optional handler give api.

  Lemma reserve_link valid api :
    links runtime receiver valid read optional handler give api -∗ realizes valid api.
  Proof.
    exact (CheckFrame.link runtime (list_roots γ loans) receiver valid read optional
      handler give api).
  Qed.

  Theorem implement valid :
    supported c pool -> checkable tab γ runtime -∗
    contract state receiver owned model valid read optional handler give.
  Proof.
    iIntros (Hsafe) "Htest".
    iApply (implement_with_input state receiver owned hold model valid read optional
      handler give (member loans) with "[] [] [] [Htest]").
    - iApply HandleLoan.resolve.
    - iApply HandleLoan.nullable.
    - iApply (ExtendedShared.implement c pool loans γ η Hsafe).
    - iApply HandleLoan.publish. by iApply CheckFrame.pointer.
  Qed.

  Theorem api valid fn :
    supported c pool -> checkable tab γ runtime -∗ realizes valid fn -∗
    compact_extended state receiver owned model valid fn.
  Proof.
    iIntros (Hsafe) "Htest Hbody".
    iApply (ExtendedExport.bind state receiver owned model valid read optional handler give
      fn with "[Htest] Hbody"). by iApply implement.
  Qed.
End Shared.
