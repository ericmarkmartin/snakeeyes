From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import BuildValue.
From SnakeEyes.Iris Require Import Contract Ownership RootList ArgumentList Loan LoanList
  CoveredLoans BuildValue.

Section Names.
  Context {Handle Id : Type}.
  Implicit Types (args : list (ownership * (Handle * Id))).

  Lemma all_loans args loans :
    covers loans (inputs Retain args) ->
    covers (loans ++ inputs Transfer args) args.*2.
  Proof.
    intros Hcover x Hx. apply elem_of_app.
    destruct (inputs_complete args _ Hx) as [Hin|Hin]; [left; by apply Hcover|by right].
  Qed.

  Lemma transfer_items args :
    (inputs Transfer args).*2 = inputs Transfer (tagged_map snd args).
  Proof. induction args as [|[[] [p x]] tail IH]; first done; [exact IH|exact (f_equal (cons x) IH)]. Qed.

  Lemma tagged_items args :
    (tagged_map snd args).*2 = args.*2.*2.
  Proof. induction args as [|[mode [p x]] tail IH]; first done. exact (f_equal (cons x) IH). Qed.

  Lemma combine_tags args : combine args.*1 args.*2.*2 = tagged_map snd args.
  Proof. induction args as [|[mode [p x]] tail IH]; first done. exact (f_equal (cons (mode,x)) IH). Qed.
End Names.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id} {Handle W E : Type}.
  Variable γ : object_names.
  Variable receive move : Handle -> Id -> iProp Σ.
  Local Notation hold := (root γ).

  (* A transferred pointer may be decoded like an ordinary loan. Its
     closing continuation hands over the strong graph root instead
     of restoring a permission to the caller. *)
  Definition handover : iProp Σ :=
    (□ ∀ p x, move p x -∗ receive p x ∗ (receive p x -∗ hold x))%I.

  Lemma open_transfers actual :
    handover -∗ borrowed_list move actual -∗
      borrowed_list receive actual ∗
      (borrowed_list receive actual -∗ list_roots γ actual.*2).
  Proof.
    induction actual as [|[p x] tail IH].
    - iIntros "_ _". by rewrite /borrowed_list /list_roots /=.
    - iIntros "#Hmove [Hx Ht]".
      iDestruct ("Hmove" with "Hx") as "[Hx Hclose]".
      iDestruct (IH with "Hmove Ht") as "[Ht Hrest]".
      iSplitL "Hx Ht"; first by iFrame.
      iIntros "[Hx Ht]". iSplitL "Hx Hclose".
      + by iApply "Hclose".
      + by iApply "Hrest".
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable read : binding Σ Handle Id.
  Variable is_live : W -> Id -> Prop.

  Lemma resolve_inputs args loans w :
    covers loans (inputs Retain args) ->
    handover -∗ loan_spec runtime receive hold read -∗ readable runtime hold is_live -∗
    borrowed_list receive loans -∗ borrowed_list move (inputs Transfer args) -∗
    runtime w None -∗ run (list_binding read) args.*2.*1 (λ xs,
      ⌜xs = args.*2.*2 ∧ Forall (is_live w) xs⌝ ∗
      borrowed_list receive loans ∗ list_roots γ (inputs Transfer (tagged_map snd args)) ∗
      runtime w None).
  Proof.
    iIntros (Hcover) "#Hmove #Hread #Hlive Hl Hm Hw".
    iDestruct (open_transfers with "Hmove Hm") as "[Hm Hclose]".
    iPoseProof (resolve_covered read runtime receive hold is_live _ _ w
      (all_loans args loans Hcover) with "Hread Hlive [Hl Hm] Hw") as "H".
    { rewrite /borrowed_list big_sepL_app. by iFrame. }
    iApply (run_wand (list_binding read) with "H"). iIntros (xs) "($ & Hargs & $)".
    iEval (rewrite /borrowed_list big_sepL_app) in "Hargs".
    iDestruct "Hargs" as "[$ Hm]". rewrite -transfer_items. by iApply "Hclose".
  Qed.
End Transfer.
