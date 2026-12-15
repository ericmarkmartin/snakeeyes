From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop Protocol ConsumeIterator.
From SnakeEyes.Iris Require Import Contract Effects Keyed Methods Publication RootedOperation
  IteratorNext Loop BoundedLoop Realization LengthConversion.

Section Consume.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : consume_protocol W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable admitted : W -> O -> O -> Prop.
  Local Notation loan := (logical_handle hold).
  Local Notation result := (api_result unit E).
  Local Notation pair := (O * O)%type.
  Variables (next : binding Σ O (api_result (option O) E)) (put : binding Σ pair result)
    (drop : binding Σ O unit).

  Definition step : binding Σ pair (pair + result).
  Proof.
    refine {| run := λ arg Φ, run next arg.2 (λ item, match item with
    | Returned (Some key) => run put (arg.1,key) (λ out, match out with
      | Returned _ => run drop key (λ _, Φ (inl arg))
      | Raised e => run drop arg.2 (λ _, run drop key (λ _, Φ (inr (Raised e))))
      end)
    | Returned None => run drop arg.2 (λ _, Φ (inr (Returned tt)))
    | Raised e => run drop arg.2 (λ _, Φ (inr (Raised e)))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand next with "H").
    iIntros ([[key|]|e]) "H".
    - iApply (run_wand put with "H"). iIntros ([u|e]) "H".
      + iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
      + iApply (run_wand drop with "H"). iIntros (_) "H".
        iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition pre (a : pair) (w : W) : iProp Σ :=
    (⌜active m admitted a.1 a.2 w⌝ ∗ hold a.1 ∗ hold a.2 ∗ runtime w None)%I.
  Definition post (a : pair) (w : W) (out : result) : iProp Σ :=
    (∃ after, ⌜drain m a.1 a.2 w out after⌝ ∗ hold a.1 ∗ runtime after (pending out))%I.

  Definition advancing (decrease : pair -> W -> pair -> W -> Prop) :=
    forall x it w after, active m admitted x it w ->
      consume_step m x it tt w (Returned (inl tt)) after ->
      decrease (x,it) w (x,it) after.

  Lemma implement_step has allowed decrease :
    advancing decrease ->
    safety m admitted has allowed ->
    next_entry_spec runtime loan hold has (next_item m) next -∗
    keyed_spec runtime loan loan allowed (accept_item m) put -∗
    drop_value_spec runtime hold (release_item m) drop -∗
    step_rule step pre post decrease.
  Proof.
    intros Hprogress Hs. iIntros "#Hnext #Hput #Hdrop !>" ([x it] w) "(%Hactive & Hx & Hit & Hw)".
    have Hvalid := can_read _ _ _ _ Hs x it w Hactive.
    iApply (run_wand next with "(Hnext [//] [Hit] Hw)"); first by iFrame.
    iIntros ([[key|]|e]) "H".
    - iDestruct "H" as (mid Hread) "([[ _ Hit] Hkey] & Hw)".
      have Hvalid' := can_store _ _ _ _ Hs x it w key mid Hactive Hread.
      iApply (run_keyed runtime loan loan allowed (accept_item m)
        put x key x key mid _ Hvalid' with "Hput [Hx] [Hkey] Hw"); [by iFrame|by iFrame|].
      iIntros ([[]|e] accepted Hstore) "[_ Hx] [_ Hkey] Hw".
      + iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hrelease) "Hw".
        have Hstep := Continue _ _ _ tt _ _ _ _ _ Hread Hstore Hrelease.
        iExists after. iSplit; [iPureIntro; exact (Hprogress _ _ _ _ Hactive Hstep)|].
        iSplitL "Hx Hit Hw".
        { iFrame. iPureIntro. exact (resumed _ _ _ _ _ _ Hactive Hstep). }
        iIntros (out) "H". iDestruct "H" as (last Htail) "[Hx Hw]".
        iExists last. iFrame. iPureIntro. eapply Advance; [exact Hstep|exact Htail].
      + iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (_) "H".
        iDestruct "H" as (closed Hclose) "Hw".
        iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hrelease) "Hw".
        iExists after. iFrame. iPureIntro. apply Fail. eapply StoreError; eassumption.
    - iDestruct "H" as (mid Hread) "([[_ Hit] _] & Hw)".
      iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hrelease) "Hw".
      iExists after. iFrame. iPureIntro. apply Finish. eapply Done; eassumption.
    - iDestruct "H" as (mid Hread) "([[_ Hit] _] & Hw)".
      iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hrelease) "Hw".
      iExists after. iFrame. iPureIntro. apply Fail. eapply ReadError; eassumption.
  Qed.

  (* The result of get may alias the source or the destination. It
     contributes a separate reference consumed by the loop. *)
  Definition use_iterator (get : binding Σ O (api_result O E))
      (body : binding Σ pair result) : binding Σ pair result.
  Proof.
    refine {| run := λ arg Φ, run get arg.2 (λ out, match out with
    | Returned it => run body (arg.1,it) Φ
    | Raised e => Φ (Raised e)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand get with "H"). iIntros ([it|e]) "H".
    - by iApply (run_wand body with "H Hk").
    - by iApply "Hk".
  Defined.

  Definition consume_spec := keyed_spec runtime loan loan admitted (consume m).

  Definition body_spec (body : binding Σ pair result) : iProp Σ :=
    (□ ∀ x it w, ⌜initial m admitted x it w⌝ -∗ hold x -∗ hold it -∗ runtime w None -∗
      run body (x,it) (post (x,it) w))%I.

  Lemma use_body get body :
    rooted_operation runtime hold (open_stream m) get -∗
    body_spec body -∗ consume_spec (use_iterator get body).
  Proof.
    iIntros "#Hget #Hbody".
    iIntros "!>" (p q x src w Hvalid) "[-> Hx] [-> Hsrc] Hw".
    iApply (run_wand get with "(Hget Hsrc Hw)"). iIntros ([it|e]) "H".
    - iDestruct "H" as (mid Hopen) "([Hsrc Hit] & Hw)".
      iPoseProof ("Hbody" $! x it mid with "[] Hx Hit Hw") as "H".
      { iPureIntro. by exists src,w. }
      iApply (run_wand body with "H").
      iIntros (out) "H". iDestruct "H" as (after Hrun) "[Hx Hw]".
      iExists after. iFrame. iSplit; last done. iPureIntro. by exists (Returned it),mid.
    - iDestruct "H" as (mid Hopen) "([Hsrc _] & Hw)".
      iExists mid. iFrame. iSplit; last done. iPureIntro. by exists (Raised e),mid.
  Qed.

  Lemma implement_consume has allowed get body :
    safety m admitted has allowed ->
    rooted_operation runtime hold (open_stream m) get -∗
    next_entry_spec runtime loan hold has (next_item m) next -∗
    keyed_spec runtime loan loan allowed (accept_item m) put -∗
    drop_value_spec runtime hold (release_item m) drop -∗
    unfolds_loop step body -∗ consume_spec (use_iterator get body).
  Proof.
    intros Hs. iIntros "#Hget #Hnext #Hput #Hdrop #Hunfold".
    have Hprogress : advancing (λ _ _ _ _, True) by intros x it w after _ _.
    iPoseProof (implement_step _ _ _ Hprogress Hs with "Hnext Hput Hdrop") as "#Hstep".
    iPoseProof (forget_rule step pre post _ with "Hstep") as "#Hforget".
    iPoseProof (implement_loop step pre post body with "Hunfold Hforget") as "#Hbody".
    iApply (use_body with "Hget"). iIntros "!>" (x it w Hstart) "Hx Hit Hw".
    iApply "Hbody". iFrame. iPureIntro.
    exact (Beginning (consume_step m x it) (λ _, tt) (initial m admitted x it) w Hstart).
  Qed.

  Lemma bounded_consume has allowed get fallback n rank :
    safety m admitted has allowed ->
    advancing (decreases rank) ->
    (forall x it w, initial m admitted x it w -> (rank (x,it) w < n)%nat) ->
    rooted_operation runtime hold (open_stream m) get -∗
    next_entry_spec runtime loan hold has (next_item m) next -∗
    keyed_spec runtime loan loan allowed (accept_item m) put -∗
    drop_value_spec runtime hold (release_item m) drop -∗
    consume_spec (use_iterator get (unroll step fallback n)).
  Proof.
    intros Hs Hprogress Hbound. iIntros "#Hget #Hnext #Hput #Hdrop".
    iPoseProof (implement_step _ _ _ Hprogress Hs with "Hnext Hput Hdrop") as "#Hstep".
    iPoseProof (bounded_loop step pre post fallback rank n with "Hstep") as "#Hbody".
    iApply (use_body with "Hget"). iIntros "!>" (x it w Hstart) "Hx Hit Hw".
    iApply ("Hbody" with "[] [Hx Hit Hw]").
    - iPureIntro. by apply Hbound.
    - iFrame. iPureIntro.
      exact (Beginning (consume_step m x it) (λ _, tt) (initial m admitted x it) w Hstart).
  Qed.

  Lemma realize_step :
    realizable next -> realizable put -> realizable drop -> realizable step.
  Proof.
    iIntros (Hnext Hput Hdrop [x it] Φ) "H".
    iMod (Hnext it _ with "H") as ([[key|]|e]) "H".
    - iMod (Hput (x,key) _ with "H") as ([u|e]) "H".
      + iMod (Hdrop key _ with "H") as (_) "H". by iExists (inl (x,it)).
      + iMod (Hdrop it _ with "H") as (_) "H".
        iMod (Hdrop key _ with "H") as (_) "H". by iExists (inr (Raised e)).
    - iMod (Hdrop it _ with "H") as (_) "H". by iExists (inr (Returned tt)).
    - iMod (Hdrop it _ with "H") as (_) "H". by iExists (inr (Raised e)).
  Qed.

  Lemma realize_iterator get body :
    realizable get -> realizable body -> realizable (use_iterator get body).
  Proof.
    iIntros (Hget Hbody [x src] Φ) "H".
    iMod (Hget src _ with "H") as ([it|e]) "H".
    - by iApply (Hbody (x,it)).
    - by iExists (Raised e).
  Qed.
End Consume.
