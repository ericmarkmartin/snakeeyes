From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  IteratorAcquisition ListConversion ConversionProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation ExceptionFilter
  LengthConversion IteratorAcquisition Ownership GraphTransition RootExchange StorageRead
  Realization.

(* A proved implementation of the general relation also implements its
   deterministic specialization when every outcome agrees with it. *)
Lemma deterministic {Σ W O E} (runtime : W -> option E -> iProp Σ) hold
    (step : O -> effect W O E) (f : O -> program W O E) entry :
  (forall x, implements (step x) (f x)) ->
  rooted_operation runtime hold step entry -∗
  rooted_operation runtime hold (λ x, related (f x)) entry.
Proof.
  intros Hrun. iIntros "#Hentry !>" (x w) "Hx Hw".
  iApply (run_wand with "(Hentry Hx Hw)"). iIntros (out) "H".
  iDestruct "H" as (after Hstep) "[Hres Hw]". iExists after. iFrame.
  iPureIntro. by apply (Hrun x w).
Qed.

(* The interpreter's account includes the references retained in its
   world. Each primitive may transfer occurrences between that account,
   the caller and the exception indicator. *)
Section Exchange.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Local Notation empty := (λ _ : Id, @nil Id).
  Hypothesis Hlive : forall x, live pool x.

  Definition invoke (f : Id -> program W Id Id) :=
    call γ pool η kept f empty (λ x, [x]).
  Definition drop (release : Id -> option Id -> W -> W) :=
    exchange γ pool η kept (λ x w err, (tt,release x err w,err)) (λ x, [x]) (λ _, []).
  Definition test (matches : Id -> bool) :=
    storage_read runtime (λ _ x, Some (matches x)).
  Definition replace (explain : diagnostic W Id Id) :=
    exchange γ pool η kept (λ a : Id * Id, λ w _,
      let r := explain a.1 a.2 w in (r.1,r.2,Some r.1)) (λ _, []) empty.

  Lemma invoke_ok f :
    ⊢ rooted_operation runtime hold (λ x, related (f x)) (invoke f).
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_effect_frame with "Hx").
    iPoseProof (run_call γ pool η kept f empty (λ x, [x]) x w with "Hw []")
      as "H"; first by rewrite RootExchange.none.
    iApply (run_effect_wand with "H"). iIntros ([y|e] after _) "Hr"; last done.
    by iEval (rewrite /success_refs RootExchange.one) in "Hr".
  Qed.

  Lemma drop_ok release :
    ⊢ drop_value_spec runtime hold (released release) (drop release).
  Proof.
    iIntros "!>" (x err w) "Hx Hw". iExists w,err. iFrame "Hw".
    iSplitL "Hx"; first by rewrite RootExchange.one.
    iIntros "Hw _". iExists (release x err w). by iFrame.
  Qed.

  Lemma test_ok matches :
    ⊢ exception_test_spec runtime matches (test matches).
  Proof.
    iIntros "!>" (e w) "Hw". iExists w,(Some e),(matches e). iFrame.
    iSplit; first done. by iIntros "$".
  Qed.

  Lemma replace_ok matches explain carried :
    ⊢ explanation_spec runtime hold matches (diagnosis explain) carried (replace explain).
  Proof.
    iIntros "!>" (x e w _) "HP Hx Hw". iExists w,(Some e). iFrame "Hw".
    iSplit; first by rewrite RootExchange.none.
    iIntros "Hw _". iExists (explain x e w).2. by iFrame.
  Qed.

  Lemma realize_invoke f : realizable (invoke f).
  Proof. exact (realize_call γ pool η kept f empty (λ x, [x]) Hlive). Qed.
  Lemma realize_drop release : realizable (drop release).
  Proof. unfold drop. apply realize_exchange. exact Hlive. Qed.
  Lemma realize_test matches : realizable (test matches).
  Proof. unfold test. apply realize_storage_read. Qed.
  Lemma realize_replace explain : realizable (replace explain).
  Proof. unfold replace. apply realize_exchange. exact Hlive. Qed.
End Exchange.
