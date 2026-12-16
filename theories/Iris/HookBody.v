From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError DirectImport HookBody.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase
  Loan ScalarLoan ResultLoan SuccessLoan LoanStage ReleaseAll ReleaseRealization
  LengthConversion Realization RealizeEffects HookCall.

Section Operations.
  Context (Σ : gFunctors) (O E : Type).
  Local Notation reply A := (api_result A E).
  Record entries := {
    create_from : binding Σ unit (reply O);
    environment : binding Σ unit (reply (O * O)%type);
    lookup_hook : binding Σ O (reply O);
    dispatch : binding Σ (hook_args O) (reply O);
    read_module : binding Σ O (reply (option O));
    missing_key : binding Σ O (reply O);
    dispose : binding Σ O unit
  }.
End Operations.

Section Assembly.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation pair := (O * O)%type.
  Local Notation three := (pair * O)%type.
  Local Notation both := (together hold hold).
  Local Notation all := (together both hold).
  Local Notation make := (create_from _ _ _ b).
  Local Notation source := (environment _ _ _ b).
  Local Notation fetch_entry := (lookup_hook _ _ _ b).
  Local Notation call := (dispatch _ _ _ b).
  Local Notation read := (read_module _ _ _ b).
  Local Notation miss := (missing_key _ _ _ b).
  Local Notation drop := (dispose _ _ _ b).
  Local Notation hooks := (hook_entry read miss call drop).
  Local Notation dec := (release p).
  Local Notation finish := (λ a : three,release_all dec [a.1.1;a.1.2;a.2]).
  Local Notation request := (λ a : pair * three,HookArgs a.2.2 a.1.1 a.2.1.1 a.1.2).
  Local Notation body := (λ a : pair,protected p a.1 a.2).

  Definition primitives :=
    (loan_operation runtime scalar hold (λ _ : unit,allocate p) make ∗
     loan_operation runtime scalar both (λ _ : unit,context p) source ∗
     loan_operation runtime hold hold (fetch p) fetch_entry ∗
     loan_operation runtime (borrowed hold) hold (invoke p) call ∗
     loan_operation runtime hold (accepted_ref hold) (probe p) read ∗
     loan_operation runtime hold hold (λ name,reject (missing p name)) miss ∗
     drop_value_spec runtime hold dec drop)%I.

  Definition realizable_entries :=
    realizable make ∧ realizable source ∧ realizable fetch_entry ∧
    realizable call ∧ realizable read ∧ realizable miss ∧ realizable drop.

  Definition triple_drop :=
    reindex_binding (drain_binding drop) (λ a : three,[a.1.1;a.1.2;a.2]).

  Lemma triple_ok :
    drop_value_spec runtime hold dec drop -∗
    drop_value_spec runtime all finish triple_drop.
  Proof.
    iIntros "#Hdrop !>" ([[g builtins] f] err w) "[[Hg Hb] Hf] Hw".
    iApply (run_release_all runtime hold dec drop [g;builtins;f] err w
      with "Hdrop [Hg Hb Hf] Hw"). by iFrame.
  Qed.

  Definition get := reindex_binding fetch_entry (@snd O O).
  Definition action := reindex_binding hooks request.
  Definition use_environment := stage get action (pair_drop drop) triple_drop.
  Definition access := result_entry (reindex_binding source (λ _ : pair,tt)) use_environment.
  Definition entry := result_entry (reindex_binding make (λ _ : O,tt)) (release_entry access drop).

  Lemma implement_use :
    loan_operation runtime hold hold (fetch p) fetch_entry -∗
    loan_operation runtime (borrowed hold) hold (run_hook p) hooks -∗
    drop_value_spec runtime hold dec drop -∗
    result_service runtime both both hold body use_environment.
  Proof.
    iIntros "#Hget #Hcall #Hdrop".
    iApply (implement_stage runtime both both hold hold get action (pair_drop drop)
      triple_drop (λ a,fetch p a.2) (λ a t,run_hook p (request (a,t)))
      (drop_pair dec) finish with "[] [] [] []").
    - iIntros "!>" ([g builtins] w) "[Hg Hb] Hw".
      iApply (run_effect_wand with "(Hget Hb Hw)"). iIntros (out t _) "[Hb Hout]". by iFrame.
    - iIntros "!>" ([[name xs] [[g builtins] f]] w) "[[Hname Hxs] [[Hg Hb] Hf]] Hw".
      iPoseProof ("Hcall" $! (HookArgs f name g xs) w with "[Hname Hxs Hg Hf] Hw")
        as "H"; first by iFrame.
      iApply (run_effect_wand with "H").
      iIntros (out t _) "[(Hname & Hxs & Hg & Hf) Hout]". by iFrame.
    - by iApply (implement_pair_drop with "Hdrop").
    - by iApply (triple_ok with "Hdrop").
  Qed.

  Lemma implement_access :
    loan_operation runtime scalar both (λ _ : unit,context p) source -∗
    result_service runtime both both hold body use_environment -∗
    loan_operation runtime both hold (λ a,chain (context p) (body a)) access.
  Proof.
    iIntros "#Henv #Huse".
    iApply (implement_result runtime both both hold _ use_environment (λ _,context p) body
      with "[] Huse").
    iIntros "!>" (a w) "Ha Hw".
    iPoseProof ("Henv" $! tt w with "[] Hw") as "H"; first done.
    iApply (run_effect_wand with "H"). iIntros (r t _) "[_ H]". by iFrame.
  Qed.

  Theorem implement_entry :
    primitives -∗ loan_operation runtime hold hold (import_name p) entry.
  Proof.
    iIntros "(#Hmake & #Henv & #Hget & #Hcall & #Hread & #Hmiss & #Hdrop)".
    iPoseProof (hook_ok p runtime hold read miss call drop with "Hcall Hread Hmiss Hdrop") as "#Hhook".
    iApply (implement_result runtime hold hold hold _ (release_entry access drop)
      (λ _,allocate p) (λ name xs, cleanup dec xs
        (chain (context p) (protected p name xs))) with "[] []").
    - iIntros "!>" (name w) "Hname Hw".
      iPoseProof ("Hmake" $! tt w with "[] Hw") as "H"; first done.
      iApply (run_effect_wand with "H"). iIntros (r t _) "[_ H]". by iFrame.
    - iApply (release_result runtime hold hold hold access drop
        (λ name xs,chain (context p) (protected p name xs)) dec with "[] Hdrop").
      iApply (implement_access with "Henv []").
      by iApply (implement_use with "Hget Hhook Hdrop").
  Qed.

  Lemma realize_entry : realizable_entries -> realizable entry.
  Proof.
    intros (Hmake & Henv & Hget & Hcall & Hread & Hmiss & Hdrop).
    have Hhook : realizable hooks by apply realize_hook.
    have Hu : realizable use_environment.
    { apply realize_stage; [by apply realize_reindex|by apply realize_reindex|
        by apply realize_pair_drop|]. apply realize_reindex. by apply realize_drain. }
    have Ha : realizable access by apply realize_result; [by apply realize_reindex|done].
    apply realize_result; first by apply realize_reindex. by apply realize_release.
  Qed.
End Assembly.
