From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects CacheProgram CacheBuilder
  NamespaceProgram ExecProgram PathDecode PathProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Loan LoanFrame
  ResultLoan ScalarLoan CountedTransition RegisteredReply RegisteredStorage
  RegisteredClear Realization PathDecode.

Section Paths.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation obj := (objects c).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation get := (λ _ : unit,bootstrap obj).
  Local Notation q := (PathProgram.counted c).

  Definition supported :=
    ready pool Some (decode_file c) ∧ ready pool Some get ∧ ready pool Some (derive c).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation pair := (together hold hold).
  Local Notation reply f := (answer γ pool η Some f).

  Definition services := Entries (reply (decode_file c)) (reply get) (reply (derive c))
    (RegisteredClear.entry γ pool η (dismiss c)) (RegisteredStorage.drop p γ pool η).

  Lemma realize : realized services.
  Proof.
    repeat apply conj.
    - apply realize_answer.
    - apply realize_answer.
    - apply realize_answer.
    - apply RegisteredClear.realize.
    - apply realize_counted.
  Qed.

  (* The caller chooses which storage backs its filesystem strings.
     Keeping a separate resource pinned also works through clearing
     the exception from the optional source-file query. *)
  Theorem implement (bytes : text -> iProp Σ) (pin : iProp Σ) :
    supported -> ⊢ primitives q (reserved pin current) hold bytes services.
  Proof.
    intros (Hd & Hr & Hi). iSplit.
    - iApply (reserve_loan pin current bytes hold (filesystem q) (convert services)).
      iApply (implement_reply γ pool η Some (decode_file c) bytes Hd).
    - iSplit.
      + iApply (reserve_loan pin current scalar hold (λ _ : unit,external q) (resolve services)).
        iApply (implement_reply γ pool η Some get scalar Hr).
      + iSplit.
        * iApply (reserve_loan pin current pair hold (infer q) (request services)).
          iApply (implement_reply γ pool η Some (derive c) pair Hi).
        * iSplit.
          { iApply (reserve_clear pin current (clear q) (reset services)).
            iApply (RegisteredClear.implement γ pool η (dismiss c)). }
          iApply (reserve_drop pin current hold (PathDecode.release q) (PathDecode.drop services)).
          iApply (drop_ok p γ pool η).
  Qed.
End Paths.
