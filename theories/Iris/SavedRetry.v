From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SavedRetry.
From SnakeEyes.Iris Require Import Contract Reference ReuseInput.

Section Retry.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable error : H -> E -> iProp Σ.
  Variable input : iProp Σ.
  Variable success : O -> iProp Σ.
  Variable attempt : effect W O E.

  (* A representation may carry the bounds for a pointer test in the
     published row, separately from the new reference itself. *)
  Definition success_test : iProp Σ :=
    (□ ∀ p x, owns p x -∗ success x -∗ test p ∗ owns p x ∗ success x)%I.

  Lemma success_test_owned :
    owned_test owns test -∗ success_test.
  Proof.
    iIntros "#H !>" (p x) "Hp $". by iApply "H".
  Qed.

  Definition attempt_post w v :=
    (∃ out after, ⌜attempt w out after⌝ ∗ owned_result runtime denotes owns out after v ∗
      match out with Returned x => success x | Raised _ => input end)%I.

  Definition saved_post w first v :=
    (∃ out after, ⌜saved_retry attempt w first out after⌝ ∗
      owned_result runtime denotes owns out after v ∗
      match out with Returned x => success x | Raised _ => input end)%I.

  (* A failed retry returns the input resources. The caller can use
     both transitions, even when they raise the same exception. *)
  Lemma saved_post_failed w saved v :
    (∀ p, denotes v (Some p) -> False) ->
    saved_post w saved v -∗
    ∃ first mid last after,
      ⌜saved = Some first ∧ attempt w (Raised first) mid ∧ attempt mid (Raised last) after⌝ ∗
      runtime after (Some last) ∗ input.
  Proof.
    iIntros (Hnull) "H". iDestruct "H" as ([x|last] after Htrace) "[[Href Hw] Hextra]".
    - iDestruct "Href" as (p Hp) "_". by destruct (Hnull p Hp).
    - apply saved_retry_raised in Htrace. destruct Htrace as (first & mid & Htrace).
      iExists first, mid, last, after. by iFrame.
  Qed.

  Lemma saved_post_succeeded w saved v :
    (denotes v None -> False) ->
    saved_post w saved v -∗
    ∃ x after, ⌜saved_retry attempt w saved (Returned x) after⌝ ∗
      optional_owned denotes owns (Some x) v ∗ runtime after None ∗ success x.
  Proof.
    iIntros (Hnonnull) "H". iDestruct "H" as ([x|last] after Htrace) "[[Href Hw] Hextra]".
    - iExists x, after. by iFrame.
    - iDestruct "Href" as %Hnull. by destruct (Hnonnull Hnull).
  Qed.

  (* The second call starts after the effects of the first failure.
     Its rule is linear and need only apply at those states. The saved
     exception stays with the caller even when the retry also fails. *)
  Lemma run_saved_retry (call get : binding Σ unit V) w :
    run call tt (attempt_post w) -∗
    (∀ first mid, ⌜attempt w (Raised first) mid⌝ -∗ input -∗ runtime mid None -∗
      run call tt (attempt_post mid)) -∗
    take_spec runtime (optional_owned denotes error) get -∗ success_test -∗
    run call tt (λ v,
      (⌜denotes v None⌝ ∗ run get tt (λ u,
        ⌜∃ p, denotes u (Some p)⌝ ∗
        run call tt (λ z, ∃ first, optional_owned denotes error (Some first) u ∗
          saved_post w (Some first) z))) ∨
      ∃ p, ⌜denotes v (Some p)⌝ ∗ test p ∗ saved_post w None v)%I.
  Proof.
    iIntros "Hcall Hretry #Hget #Htest".
    iApply (run_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as ([x|first] mid Hfirst) "[[Href Hw] Hextra]".
    - iDestruct "Href" as (p Hp) "Hown".
      iDestruct ("Htest" with "Hown Hextra") as "(Htestp & Hown & Hextra)".
      iRight. iExists p. iSplit; first done. iFrame "Htestp".
      iExists (Returned x), mid. iSplit.
      { iPureIntro. split; last done. by exists x. }
      iFrame "Hw Hextra". iExists p. by iFrame.
    - iLeft. iFrame "Href".
      iApply (run_wand with "(Hget Hw)"). iIntros (u) "[Hsaved Hw]".
      iDestruct "Hsaved" as (p Hp) "Herror".
      iSplit; first by iPureIntro; exists p.
      iPoseProof ("Hretry" $! first mid with "[//] Hextra Hw") as "Hsecond".
      iApply (run_wand with "Hsecond").
      iIntros (z) "H". iDestruct "H" as (out after Hsecond) "H".
      iExists first. iSplitL "Herror"; first by iExists p; iFrame.
      iExists out, after. iSplit; last done. iPureIntro. by exists mid.
  Qed.
End Retry.
