From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects
  CacheProgram Ledger CacheLedger HookFetch RequiredRead RequiredLedger.
From SnakeEyes.Iris Require Import Contract Ownership Loan OperatorPhase Realization
  CountedTransition RegisteredReply RegisteredError RegisteredResult RegisteredCall
  PrivateReply RequiredResult RequiredLogical.

Section Wrapper.
  Context {S X : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable explain : S -> Id * S.
  Local Notation hold := (root γ).
  Local Notation state := (CountedTransition.counted γ pool η).
  Local Notation current := (registered γ pool η).
  Local Notation diagnostic := (reported (counted_error explain)).
  Definition ready := ∀ s,live pool (explain s).1.
  Definition report : binding Σ unit (option Id) :=
    RegisteredError.report γ pool η (λ _ : unit,explain) (λ _,None).

  Lemma report_ok : ready -> ⊢ report_spec report current eq diagnostic.
  Proof.
    intros Hlive. iIntros "!>" ([s rs]) "Hw".
    iApply (run_report γ pool η (λ _ : unit,explain) (λ _,None)
      tt (s,rs) None _ with "Hw"); first by intros [].
    iIntros "Hw". iSplit; first done.
    iExists (explain s).1,((explain s).2,rs). by iFrame.
  Qed.

  Variable first : binding Σ X (api_result (option Id) Id).
  Definition entry := RequiredLogical.entry current first report.

  Lemma realize : realizable first -> realizable entry.
  Proof. intros Hfirst. apply realize_entry; first done. apply realize_report. Qed.

  Variable borrow : X -> iProp Σ.
  Variable action : X -> effect (world S Id) (option Id) Id.
  Local Notation optional := (loan_operation current borrow (accepted_ref hold) action first).
  Local Notation counted := (λ x,RequiredLedger.counted (action x) explain).

  Lemma implement : ready -> optional -∗ loan_operation current borrow hold counted entry.
  Proof.
    iIntros (Hlive) "H".
    iApply (RequiredLogical.implement current borrow hold action diagnostic first
      report with "H []"). by iApply report_ok.
  Qed.

  Variable step : X -> effect S (option Id) Id.
  Hypothesis tracked : ∀ x,tracks ∅ (issued_roots id) (step x) (action x).
  Local Notation checked := (λ x,RequiredLedger.public (step x) explain).
  Local Notation account := (λ x,RequiredLedger.account _ _ explain (tracked x)).

  Theorem hidden : ready -> optional -∗
    loan_operation (private_roots γ pool η) borrow hold checked entry.
  Proof.
    iIntros (Hlive) "H". iApply (RegisteredCall.hide γ pool η borrow
      checked counted entry account). by iApply implement.
  Qed.

  Theorem execute x code s rs out t :
    ready -> realizable first -> implements (step x) code ->
    run_read code explain s = (out,t) ->
    optional -∗ borrow x -∗ state s rs None ==∗
    borrow x ∗ RegisteredResult.returned γ pool η rs out t.
  Proof.
    iIntros (Hlive Hfirst Hcode Hrun) "H Ha Hw".
    iApply (RegisteredCall.execute γ pool η borrow checked counted entry account x
      _ s rs out t (realize Hfirst) (required_ok _ _ _ Hcode) Hrun with "[H] Ha Hw").
    by iApply implement.
  Qed.
End Wrapper.
