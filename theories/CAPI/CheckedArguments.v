From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract StackExport.
From SnakeEyes.CAPI Require Import ArgumentLink HandleTable CheckedHandle CheckedList.

Section Arguments.
  Context {Id E : Type} `{!refinedcG Σ}.
  Variable tab : table Id.
  Variable publish : binding Σ (api_result Id E) val.
  Variable kind : vector_entry.
  Variable worker : binding Σ (Id * vector_args Id) (api_result Id E).

  (* The sentinel is supplied by the call shape and does not belong
     to the operands. Every operand is represented in the table. *)
  Lemma argument_domain args Φ :
    run (raw_call kind worker (checked_read tab) publish) args Φ ⊣⊢
    ⌜Forall (mapped tab) args⌝ ∗ run (raw_call kind worker (read_pointer tab) publish) args Φ.
  Proof. apply service_domain. Qed.

  Theorem restrict_arguments arity fn :
    links (read_pointer tab) publish kind worker arity fn -∗
    links (checked_read tab) publish kind worker arity fn.
  Proof.
    iIntros "#Hlink !>" (args Φ Hlen) "H".
    iEval (rewrite argument_domain) in "H". iDestruct "H" as "[_ H]".
    by iApply ("Hlink" with "[//] H").
  Qed.
End Arguments.
