From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects EffectProgram
  CacheProgram Ledger CacheLedger Accounted RunLedger.
From SnakeEyes.Iris Require Import Contract Methods OperatorPhase Ownership
  Loan RegisteredReply.

(* An interpreter may expose several logical stages as one effect.
   Accounting and the deterministic callback together justify the same
   concrete reply entry as for a single projected step. *)
Section Observed.
  Context {S A B : Type} `{Countable Id}.
  Variable item : B -> option Id.
  Variable plain : A -> effect S B Id.
  Variable action : A -> effect (world S Id) B Id.
  Variable code : A -> EffectProgram.program S B Id.
  Hypothesis balance : ∀ a,tracks ∅ (issued_roots item) (plain a) (action a).
  Hypothesis implements_code : ∀ a,implements (plain a) (code a).

  Lemma agrees a w out t :
    action a w out t ↔ observe item code (λ _,None) a w out t.
  Proof.
    destruct w as [s rs].
    pose proof (accounted_run None item _ _ _ (balance a) (implements_code a) s rs) as Hrun.
    exact (iff_trans (Hrun out t) (iff_sym (accounted_reply item code a s rs out t))).
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.

  Theorem implement :
    ready pool item code ->
    (∀ x,accepted_ref (root γ) (item x) -∗ output x) ->
    ⊢ loan_operation (registered γ pool η) input output action
      (answer γ pool η item code).
  Proof.
    intros Hsafe Houtput. iIntros "!>" (a w) "Ha Hw".
    iPoseProof (implement_reply γ pool η item code input Hsafe $! a w
      with "Ha Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (t Ho) "[[Ha Hout] Hw]".
    iExists t. iFrame. iSplit; first by iPureIntro;apply agrees.
    destruct out as [x|e]; last done. by iApply (Houtput with "Hout").
  Qed.
End Observed.
