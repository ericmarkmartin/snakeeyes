From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects WithIterator.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods RootedOperation
  LengthConversion Realization RealizeEffects.

Lemma realize_dependent {Σ A B} (entries : A -> binding Σ A B) :
  (∀ a, realizable (entries a)) -> realizable (dependent_binding entries).
Proof. intros Hentries a Φ. exact (Hentries a a Φ). Qed.

Section WithIterator.
  Context {Σ : gFunctors} {W O M N A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : O -> effect W N E.
  Variable serve : O -> M -> N -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable admitted : O -> W -> Prop.
  Variable carried : iProp Σ.
  Variable reply : A -> iProp Σ.
  Local Notation out B := (api_result B E).
  Local Notation refs := (success_refs reply).
  Local Notation input := (O * M * N)%type.

  Variable open_it : binding Σ O (out O).
  Variable snapshot : binding Σ O M.
  Variable estimate : binding Σ O (out N).
  Variable worker : binding Σ input (out A).
  Variable drop : binding Σ O unit.

  Definition capture_spec :=
    (□ ∀ it w, hold it -∗ runtime w None -∗
      run snapshot it (λ token, ⌜token = capture w it⌝ ∗ hold it ∗ runtime w None))%I.
  Definition estimate_spec :=
    (□ ∀ src w, hold src -∗ runtime w None -∗
      run_effect runtime estimate src (hint src) w (λ _ _, hold src))%I.
  Definition worker_spec :=
    (□ ∀ it token n w, ⌜ready get capture hint admitted it token n w⌝ -∗
      carried -∗ hold it -∗ runtime w None -∗
      run_effect runtime worker (it,token,n) (serve it token n) w
        (λ r _, carried ∗ hold it ∗ refs r))%I.

  Definition work_binding it token :=
    chain_binding estimate (reindex_binding worker (λ n, (it,token,n))).
  Definition start (src : O) : binding Σ O (out A).
  Proof.
    refine {| run := λ it Φ, run snapshot it (λ token, run (work_binding it token) src Φ) |}.
    iIntros (it Φ Ψ) "H Hk". iApply (run_wand snapshot with "H").
    iIntros (token) "H". by iApply (run_wand (work_binding it token) with "H Hk").
  Defined.
  Definition entry :=
    dependent_binding (λ src, chain_binding open_it (cleanup_binding (start src) drop)).

  Lemma after_open src w it mid :
    admitted src w -> get src w (Returned it) mid ->
    capture_spec -∗ estimate_spec -∗ worker_spec -∗
    hold src -∗ carried -∗ hold it -∗ runtime mid None -∗
    run_effect runtime (start src) it (work hint serve src it (capture mid it)) mid
      (λ r _, hold src ∗ carried ∗ hold it ∗ refs r).
  Proof.
    iIntros (Hvalid Hget) "#Hcap #Hhint #Hworker Hsrc Hcarry Hit Hw".
    iApply (run_wand snapshot with "(Hcap Hit Hw)"). iIntros (token) "(-> & Hit & Hw)".
    iPoseProof ("Hhint" $! src mid with "Hsrc Hw") as "H".
    iPoseProof (run_effect_frame _ _ _ _ _ _ (carried ∗ hold it)%I
      with "[Hcarry Hit] H") as "H"; first by iFrame.
    iApply (run_chain with "H []").
    - iIntros (e next _) "[[Hcarry Hit] Hsrc]". by iFrame.
    - iIntros (n next Hhint) "[[Hcarry Hit] Hsrc] Hw".
      iApply (run_effect_frame with "Hsrc").
      iApply ("Hworker" with "[] Hcarry Hit Hw"). iPureIntro. by exists src,w,mid.
  Qed.

  Lemma run_entry src w :
    admitted src w ->
    rooted_operation runtime hold get open_it -∗
    capture_spec -∗ estimate_spec -∗ worker_spec -∗
    drop_value_spec runtime hold release drop -∗
    hold src -∗ carried -∗ runtime w None -∗
    run_effect runtime entry src (using_iterator get capture hint serve release src) w
      (λ r _, hold src ∗ carried ∗ refs r).
  Proof.
    iIntros (Hvalid) "#Hget #Hcap #Hhint #Hworker #Hdrop Hsrc Hcarry Hw".
    iPoseProof ("Hget" $! src w with "Hsrc Hw") as "H".
    iPoseProof (run_effect_frame _ _ _ _ _ _ carried with "Hcarry H") as "H".
    iApply (run_chain runtime open_it (cleanup_binding (start src) drop) src _
      (prepared capture hint serve release src) w _ _ with "H []").
    - iIntros (e mid _) "[Hcarry [Hsrc _]]". by iFrame.
    - iIntros (it mid Hget) "[Hcarry [Hsrc Hit]] Hw".
      iPoseProof (after_open _ _ _ _ Hvalid Hget with "Hcap Hhint Hworker Hsrc Hcarry Hit Hw") as "H".
      iApply (run_cleanup with "H []").
      iIntros (r done _) "(Hsrc & Hcarry & Hit & Hr) Hw".
      iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (_) "H".
      iDestruct "H" as (last Hdrop) "Hw". iExists last. by iFrame.
  Qed.

  Lemma realize_entry :
    realizable open_it -> realizable snapshot -> realizable estimate ->
    realizable worker -> realizable drop -> realizable entry.
  Proof.
    intros Hopen Hcap Hhint Hworker Hdrop. unfold entry. apply realize_dependent.
    intros src. apply realize_chain; first exact Hopen.
    apply realize_cleanup; last exact Hdrop. iIntros (it Ψ) "H".
    iMod (Hcap it _ with "H") as (token) "H".
    have Hwork : realizable (work_binding it token).
    { apply realize_chain; [exact Hhint|apply realize_reindex; exact Hworker]. }
    by iApply (Hwork src).
  Qed.
End WithIterator.
