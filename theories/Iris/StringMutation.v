From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringMutation.
From SnakeEyes.Iris Require Import Contract.

Section Append.
  Context {Σ : gFunctors} {W O E Handle S : Type}.
  Variable model : mutation_model W O E.
  Variable bound : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> O -> iProp Σ.
  Variable slot : S -> option O -> iProp Σ.
  Variable live owned : Handle -> option O -> iProp Σ.

  Definition concat_spec (entry : binding Σ (Handle * Handle) (api_result O E)) :=
    unary_spec runtime (λ p pair, receiver p.1 pair.1 ∗ receiver p.2 pair.2)%I
      (λ pair, concat model bound ByteArray pair.1 pair.2) entry.

  Definition right_pre mode :=
    match mode with Keep => live | Consume => owned end.
  Definition right_post mode h obj : iProp Σ :=
    match mode with Keep => live h obj | Consume => emp end.

  Definition append_post kind mode p q left right w err : iProp Σ :=
    (right_post mode q right ∗ ∃ result next after,
      ⌜append model bound kind mode left right w err result next after⌝ ∗
      slot p result ∗ runtime after next)%I.

  Definition append_spec kind mode (entry : binding Σ (S * Handle) unit) : iProp Σ :=
    (□ ∀ p q left right w err, ⌜err = None ∨ left = None ∨ right = None⌝ -∗
       slot p left -∗ right_pre mode q right -∗ runtime w err -∗
       run entry (p,q) (λ _, append_post kind mode p q left right w err))%I.

  Lemma run_null_concat entry p q right w err :
    append_spec ByteSequence Consume entry -∗ slot p None -∗ owned q right -∗
    runtime w err -∗ run entry (p,q) (λ _, slot p None ∗
      ∃ after, ⌜drop model right err w after⌝ ∗ runtime after err)%I.
  Proof.
    iIntros "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q None right w err with "[] Hp Hq Hw") as "Hcall"; first by auto.
    iApply (run_wand with "Hcall"). iIntros (_) "[_ H]".
    iDestruct "H" as (result next after Hproof) "[Hp Hw]".
    destruct (concat_null _ _ _ _ _ _ _ _ Hproof) as [-> [-> Hdrop]]. by iFrame.
  Qed.

  Definition intern_spec (entry : binding Σ S unit) : iProp Σ :=
    (□ ∀ p x s w, ⌜string_view (strings (codecs model)) w x s⌝ -∗
       slot p (Some x) -∗ runtime w None -∗
       run entry p (λ _, ∃ obj after, ⌜intern model x s w obj after⌝ ∗
         slot p (Some obj) ∗ runtime after None))%I.

  Lemma run_interned entry p x s w existing :
    string_view (strings (codecs model)) w x s ->
    exact_string (strings (codecs model)) w x = true ->
    interned model w s = Some existing ->
    intern_spec entry -∗ slot p (Some x) -∗ runtime w None -∗
    run entry p (λ _, slot p (Some existing) ∗ ∃ after, runtime after None ∗
      ⌜string_view (strings (codecs model)) after existing s⌝)%I.
  Proof.
    iIntros (Hx Htype He) "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi [//] Hp Hw)"). iIntros (_) "H".
    iDestruct "H" as (obj after Hproof) "[Hp Hw]". unfold intern in Hproof.
    rewrite Htype He in Hproof. destruct Hproof as [Hview [_ [-> _]]]. by iFrame.
  Qed.
End Append.

Section Storage.
  Context {Σ : gFunctors} {W O E Handle V : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable handle : Handle -> O -> cells -> iProp Σ.
  Variable index code : V -> Z -> Prop.
  Local Notation status := (api_result unit E).

  Definition resize_spec kind (entry : binding Σ (Handle * V) status) : iProp Σ :=
    (□ ∀ p v x old n w, ⌜index v n⌝ -∗ ⌜resize_allowed kind n⌝ -∗
       ⌜storage_view model kind w x old⌝ -∗ handle p x old -∗ runtime w None -∗
       run entry (p,v) (λ out, ∃ y data after,
         ⌜resize model kind x old n w y data out after⌝ ∗ handle p y data ∗
         runtime after (pending_error out)))%I.

  Lemma run_same_size kind entry p v x old w :
    index v (Z.of_nat (length old)) -> storage_view model kind w x old ->
    resize_spec kind entry -∗ handle p x old -∗ runtime w None -∗
    run entry (p,v) (λ out, ⌜out = Returned tt⌝ ∗ handle p x old ∗ runtime w None)%I.
  Proof.
    iIntros (Hn Hview) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p v x old (Z.of_nat (length old)) w with "[//] [] [//] Hp Hw")
      as "Hcall"; first by iPureIntro; destruct kind; simpl; lia.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (y data after Hproof) "[Hp Hw]".
    destruct (unchanged_size _ _ _ _ _ _ _ _ _ Hproof) as [-> [-> [-> ->]]]. by iFrame.
  Qed.

  Definition write_spec (entry : binding Σ (Handle * V * V) status) : iProp Σ :=
    (□ ∀ p v c x old i ch w, ⌜index v i⌝ -∗ ⌜code c ch⌝ -∗
       ⌜storage_view model Characters w x old⌝ -∗ handle p x old -∗ runtime w None -∗
       run entry (p,v,c) (λ out, ∃ data after, ⌜write model x old i ch w data out after⌝ ∗
         handle p x data ∗ runtime after (pending_error out)))%I.
End Storage.
