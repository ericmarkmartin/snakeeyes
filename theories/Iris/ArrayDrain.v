From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop ArrayDrain.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase Loop
  BoundedLoop Realization RealizeEffects WithIterator.

Section Drain.
  Context {Σ : gFunctors} {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable admitted : O -> M -> N -> W -> Prop.
  Variable carried : iProp Σ.
  Variable owns : C -> iProp Σ.
  Variable reply : A -> iProp Σ.
  Local Notation out B := (api_result B E).
  Local Notation item := (success_refs (accepted_ref hold)).
  Local Notation cursor := (success_refs owns).
  Local Notation refs := (success_refs reply).
  Local Notation config := (O * M * C)%type.
  Local Notation input := (O * M * N)%type.
  Local Notation current := (λ it token, active m it token admitted).
  Variable allocate : binding Σ N (out C).
  Variable next : binding Σ (O * M) (out (option O)).
  Variable append : binding Σ (C * O) (out C).
  Variable seal : binding Σ C (out A).
  Variable discard : binding Σ C unit.

  Definition allocate_spec :=
    (□ ∀ it token n w, ⌜admitted it token n w⌝ -∗ carried -∗ runtime w None -∗
      run_effect runtime allocate n (seed m n) w (λ out _, carried ∗ cursor out))%I.

  Definition read_spec :=
    (□ ∀ it token c w, ⌜current it token c w⌝ -∗ hold it -∗ runtime w None -∗
      run_effect runtime next (it,token) (read m it token) w (λ out _, hold it ∗ item out))%I.

  (* The destination token and the specific incoming occurrence are
     transferred together. Failure returns neither one to the loop. *)
  Definition append_spec :=
    (□ ∀ it token c w x mid, ⌜current it token c w⌝ -∗
      ⌜read m it token w (Returned (Some x)) mid⌝ -∗
      carried -∗ owns c -∗ hold x -∗ runtime mid None -∗
      run_effect runtime append (c,x) (store m c x) mid (λ out _, carried ∗ cursor out))%I.

  Definition finish_spec :=
    (□ ∀ it token c w mid, ⌜current it token c w⌝ -∗
      ⌜read m it token w (Returned None) mid⌝ -∗
      carried -∗ owns c -∗ runtime mid None -∗
      run_effect runtime seal c (finish m c) mid (λ out _, carried ∗ refs out))%I.

  Definition cancel_spec :=
    (□ ∀ it token c w e mid, ⌜current it token c w⌝ -∗
      ⌜read m it token w (Raised e) mid⌝ -∗
      carried -∗ owns c -∗ runtime mid (Some e) -∗
      run discard c (λ _, ∃ last, ⌜cancel m c e mid last⌝ ∗
        carried ∗ runtime last (Some e)))%I.

  Definition step : binding Σ config (config + out A).
  Proof.
    refine {| run := λ a Φ, run next a.1 (λ r, match r with
    | Returned (Some x) => run append (a.2,x) (λ result, match result with
      | Returned d => Φ (inl (a.1,d))
      | Raised e => Φ (inr (Raised e))
      end)
    | Returned None => run seal a.2 (λ result, Φ (inr result))
    | Raised e => run discard a.2 (λ _, Φ (inr (Raised e)))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand next with "H").
    iIntros ([[x|]|e]) "H".
    - iApply (run_wand append with "H"). iIntros ([d|e]) "H"; by iApply "Hk".
    - iApply (run_wand seal with "H"). iIntros (out) "H". by iApply "Hk".
    - iApply (run_wand discard with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition pre (a : config) (w : W) : iProp Σ :=
    (⌜current a.1.1 a.1.2 a.2 w⌝ ∗ carried ∗ hold a.1.1 ∗ owns a.2 ∗ runtime w None)%I.
  Definition post (a : config) (w : W) (r : out A) : iProp Σ :=
    (∃ last, ⌜drain m a.1.1 a.1.2 a.2 w r last⌝ ∗ carried ∗
      hold a.1.1 ∗ refs r ∗ runtime last (pending r))%I.
  Definition advancing (decrease : config -> W -> config -> W -> Prop) :=
    forall it token c w d mid, current it token c w ->
      ArrayDrain.step m it token c w (Returned (inl d)) mid ->
      decrease (it,token,c) w (it,token,d) mid.

  Lemma implement_step decrease :
    advancing decrease ->
    read_spec -∗ append_spec -∗ finish_spec -∗ cancel_spec -∗
    step_rule step pre post decrease.
  Proof.
    intros Hprogress. iIntros "#Hread #Happend #Hfinish #Hcancel !>"
      ([[it token] c] w) "(%Hactive & HP & Hit & Hc & Hw)".
    iApply (run_wand next with "(Hread [//] Hit Hw)").
    iIntros ([[x|]|e]) "H".
    - iDestruct "H" as (mid Hread) "([Hit Hx] & Hw)".
      iApply (run_wand append with "(Happend [//] [//] HP Hc Hx Hw)").
      iIntros ([d|e]) "H".
      + iDestruct "H" as (after Hstore) "([HP Hd] & Hw)".
        have Hstep := Yield m it token c w x mid d after Hread Hstore.
        iExists after. iSplit; first by iPureIntro; apply (Hprogress _ _ _ _ _ _ Hactive Hstep).
        iSplitL "HP Hit Hd Hw".
        { iFrame. iPureIntro. eapply Continued; [exact Hactive|exact Hstep]. }
        iIntros (r) "H". iDestruct "H" as (last Htail) "[HP [Hit [Hr Hw]]]".
        iExists last. iFrame. iPureIntro. eapply Advance; [exact Hstep|exact Htail].
      + iDestruct "H" as (after Hstore) "([HP _] & Hw)".
        iExists after. iFrame. iPureIntro. apply Fail. eapply StoreError; eassumption.
    - iDestruct "H" as (mid Hread) "([Hit _] & Hw)".
      iApply (run_wand seal with "(Hfinish [//] [//] HP Hc Hw)").
      iIntros (r) "H". iDestruct "H" as (after Hfinish) "([HP Hr] & Hw)".
      iExists after. iFrame. iPureIntro. destruct r as [v|e].
      + apply Finish. eapply Exhausted; eassumption.
      + apply Fail. eapply FinishError; eassumption.
    - iDestruct "H" as (mid Hread) "([Hit _] & Hw)".
      iApply (run_wand discard with "(Hcancel [//] [//] HP Hc Hw)"). iIntros (_) "H".
      iDestruct "H" as (last Hcancel) "[HP Hw]". iExists last. iFrame.
      iPureIntro. apply Fail. eapply ReadError; eassumption.
  Qed.

  Definition entry (body : binding Σ config (out A)) :=
    dependent_binding (λ arg : input, chain_binding
      (reindex_binding allocate (λ p : input, p.2))
      (reindex_binding body (λ c, (arg.1,c)))).

  Definition builder_spec (worker : binding Σ input (out A)) :=
    (□ ∀ it token n w, ⌜admitted it token n w⌝ -∗ carried -∗ hold it -∗ runtime w None -∗
      run_effect runtime worker (it,token,n) (build m it token n) w
        (λ out _, carried ∗ hold it ∗ refs out))%I.

  Definition body_spec (body : binding Σ config (out A)) :=
    (□ ∀ it token n w c mid, ⌜admitted it token n w⌝ -∗
      ⌜seed m n w (Returned c) mid⌝ -∗ pre (it,token,c) mid -∗
      run body (it,token,c) (post (it,token,c) mid))%I.

  Lemma start_worker body :
    allocate_spec -∗ body_spec body -∗ builder_spec (entry body).
  Proof.
    iIntros "#Halloc #Hbody !>" (it token n w Hstart) "HP Hit Hw".
    iApply (run_wand allocate with "(Halloc [//] HP Hw)").
    iIntros ([c|e]) "H".
    - iDestruct "H" as (mid Hseed) "([HP Hc] & Hw)".
      iApply (run_wand body with "(Hbody [//] [//] [HP Hit Hc Hw])").
      { iFrame. iPureIntro. eapply Started; eassumption. }
      iIntros (r) "H". iDestruct "H" as (last Hrun) "(HP & Hit & Hr & Hw)".
      iExists last. iFrame. iPureIntro. by exists (Returned c),mid.
    - iDestruct "H" as (mid Hseed) "([HP _] & Hw)".
      iExists mid. iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.

  Lemma implement_worker body :
    allocate_spec -∗ read_spec -∗ append_spec -∗ finish_spec -∗ cancel_spec -∗
    unfolds_loop step body -∗ builder_spec (entry body).
  Proof.
    iIntros "#Halloc #Hread #Happend #Hfinish #Hcancel #Hunfold".
    have Hprogress : advancing (λ _ _ _ _, True) by intros it token c w d mid _ _.
    iPoseProof (implement_step _ Hprogress with "Hread Happend Hfinish Hcancel") as "#Hstep".
    iPoseProof (forget_rule step pre post _ with "Hstep") as "#Hforget".
    iPoseProof (implement_loop step pre post body with "Hunfold Hforget") as "#Hloop".
    iApply (start_worker with "Halloc"). iIntros "!>" (it token n w c mid _ _) "H".
    by iApply ("Hloop" with "H").
  Qed.

  Definition below (rank : config -> W -> nat) limit :=
    forall it token n w c mid, admitted it token n w -> seed m n w (Returned c) mid ->
      (rank (it,token,c) mid < limit)%nat.

  Lemma bounded_worker fallback rank limit :
    advancing (decreases rank) -> below rank limit ->
    allocate_spec -∗ read_spec -∗ append_spec -∗ finish_spec -∗ cancel_spec -∗
    builder_spec (entry (unroll step fallback limit)).
  Proof.
    intros Hprogress Hlimit. iIntros "#Halloc #Hread #Happend #Hfinish #Hcancel".
    iPoseProof (implement_step _ Hprogress with "Hread Happend Hfinish Hcancel") as "#Hstep".
    iPoseProof (bounded_loop step pre post fallback rank limit with "Hstep") as "#Hloop".
    iApply (start_worker with "Halloc"). iIntros "!>" (it token n w c mid Hvalid Hseed) "H".
    iApply ("Hloop" with "[] H"). iPureIntro. exact (Hlimit _ _ _ _ _ _ Hvalid Hseed).
  Qed.

  Lemma realize_step :
    realizable next -> realizable append -> realizable seal -> realizable discard ->
    realizable step.
  Proof.
    iIntros (Hnext Happend Hseal Hdiscard [[it token] c] Φ) "H".
    iMod (Hnext (it,token) _ with "H") as ([[x|]|e]) "H".
    - iMod (Happend (c,x) _ with "H") as ([d|e]) "H".
      + by iExists (inl (it,token,d)).
      + by iExists (inr (Raised e)).
    - iMod (Hseal c _ with "H") as (out) "H". by iExists (inr out).
    - iMod (Hdiscard c _ with "H") as (_) "H". by iExists (inr (Raised e)).
  Qed.

  Lemma realize_entry body :
    realizable allocate -> realizable body -> realizable (entry body).
  Proof.
    intros Hreserve Hbody. unfold entry. apply realize_dependent. intros arg.
    apply realize_chain; apply realize_reindex; assumption.
  Qed.

  Lemma realize_bounded fallback limit :
    realizable allocate -> realizable next -> realizable append -> realizable seal ->
    realizable discard -> realizable fallback ->
    realizable (entry (unroll step fallback limit)).
  Proof.
    intros Hreserve Hnext Happend Hseal Hdiscard Hfallback.
    apply realize_entry; first done. apply realize_unroll; last done.
    exact (realize_step Hnext Happend Hseal Hdiscard).
  Qed.
End Drain.
