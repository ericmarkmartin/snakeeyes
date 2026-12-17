From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan OperatorPhase Publication
  PairExport EvalInputs Realization RealizeEffects RealizePublication.

Definition unpack {O} (args : O * O * option O) := Env args.1.1 args.1.2 args.2.

Section Export.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable step : environment O -> effect W O E.
  Variable runner : binding Σ (environment O) (api_result O E).
  Local Notation projected := (reindex_binding runner unpack).
  Local Notation action := (λ a,step (unpack a)).
  Local Notation pair := (pair_loan hold hold).
  Local Notation local := (accepted_ref hold).
  Local Notation args := (resources hold).

  Lemma pack :
    loan_operation runtime args hold step runner -∗
    loan_operation runtime (pair_loan pair local) hold action projected.
  Proof.
    iIntros "#H !>" ([[co g] l] w) "[[Hco Hg] Hl] Hw".
    iPoseProof ("H" $! (Env co g l) w with "[Hco Hg Hl] Hw") as "Hrun"; first by iFrame.
    iApply (run_effect_wand with "Hrun"). iIntros (out t _) "[(Hco & Hg & Hl) Hr]". by iFrame.
  Qed.

  Section Handles.
    Context {H L V : Type}.
    Variable receive : H -> O -> iProp Σ.
    Variable optional : L -> option O -> iProp Σ.
    Variable denotes : V -> option H -> Prop.
    Variable owns : H -> O -> iProp Σ.
    Variable decode : binding Σ H O.
    Variable resolve : binding Σ L (option O).
    Variable give : binding Σ (api_result O E) V.

    Definition input (p : H * H * L) env :=
      (receive p.1.1 (compiled env) ∗ receive p.1.2 (global_dict env) ∗
        optional p.2 (local_map env))%I.
    Definition call := PairExport.call projected (pair_binding decode decode) resolve give.
    Definition service := PairExport.service projected denotes owns (pair_binding decode decode)
      resolve give.

    (* Loan code and globals separately. Resolving absent locals issues
       no handle, while explicit globals-as-locals has its own loan. *)
    Theorem implement :
      loan_spec runtime receive hold decode -∗
      loan_spec runtime optional local resolve -∗
      publication_spec runtime hold denotes owns give -∗
      loan_operation runtime args hold step runner -∗
      unary_spec runtime input step service.
    Proof.
      iIntros "#Hread Hlocal Hgive H".
      iPoseProof (PairExport.implement runtime hold action projected
        (pair_resources receive receive) optional pair local denotes owns
        (pair_binding decode decode) resolve give with "[] Hlocal Hgive [H]") as "#Hop".
      { by iApply (loan_pair with "Hread Hread"). }
      { by iApply pack. }
      iIntros "!>" ([[p q] r] [co g l] w) "(Hp & Hq & Hr) Hw".
      iPoseProof ("Hop" $! (p,q,r) (co,g,l) w with "[Hp Hq Hr] Hw") as "Hrun"; first by iFrame.
      iApply (run_wand with "Hrun"). iIntros (out) "H".
      iDestruct "H" as (t Ho) "[[[Hp Hq] Hr] Hw]". iExists t. by iFrame.
    Qed.

    Lemma realize :
      realizable decode -> realizable resolve -> realizable give ->
      realizable runner -> realizable service.
    Proof.
      intros Hd Hr Hg Hrun. apply PairExport.realize; [by apply realize_pair|done|done|].
      by apply realize_reindex.
    Qed.
  End Handles.

  Definition logical_input := input (logical_handle hold) (logical_handle local).
  Definition logical := service (@eq (option O)) (logical_handle hold)
    identity_binding identity_binding publish_logical.

  Theorem logical_ok :
    loan_operation runtime args hold step runner -∗
      unary_spec runtime logical_input step logical.
  Proof.
    iIntros "H". iApply (implement _ _ _ _ _ _ _ with "[] [] [] H");
      first [iApply logical_loan|iApply logical_publication].
  Qed.

  Lemma realize_logical : realizable runner -> realizable logical.
  Proof.
    intros H. apply realize; [apply realize_identity|apply realize_identity|
      apply RealizePublication.realize_logical|done].
  Qed.
End Export.
