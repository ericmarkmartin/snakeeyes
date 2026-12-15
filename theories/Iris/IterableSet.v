From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Collections ConsumeIterator IterableSet.
From SnakeEyes.Iris Require Import Contract Effects Keyed ObjectCall Methods Publication
  LengthConversion Collections ConsumeIterator Realization.

Section Factory.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : iterable_model W O E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold witness : O -> iProp Σ.
  Local Notation loan := (logical_handle hold).
  Local Notation factory := (iterable_factory m base).
  Local Notation stream := (consumer m).
  Local Notation result := (api_result O E).

  Definition argument (p : O) (input : option O) : iProp Σ :=
    (⌜input = Some p⌝ ∗ hold p ∗ witness p)%I.

  Definition eligible_spec frozen : iProp Σ :=
    (□ ∀ src w, witness src -∗ runtime w None -∗ ⌜eligible m base frozen src w⌝)%I.

  Definition allocation_spec (alloc : binding Σ bool result) : iProp Σ :=
    (□ ∀ frozen w, runtime w None -∗
      run_effect runtime alloc frozen (allocate m frozen) w
        (λ out _, success_refs hold out))%I.

  (* Tracking is needed only for a fully populated, as yet unpublished
     destination. The fill trace is the evidence supplied to the tracker. *)
  Definition ready frozen x done :=
    exists src before mid, ordinary m base mid src /\
      allocate m frozen before (Returned x) mid /\
      consume stream x src mid (Returned tt) done.

  Definition tracking_spec (seal : binding Σ (bool * O) unit) : iProp Σ :=
    (□ ∀ frozen x done, ⌜ready frozen x done⌝ -∗ hold x -∗ runtime done None -∗
      run seal (frozen,x) (λ _, ∃ after,
        ⌜sealed m base frozen x done after⌝ ∗ hold x ∗ runtime after None))%I.

  Variables (alloc : binding Σ bool result) (fill : binding Σ (O * O) (api_result unit E))
    (seal : binding Σ (bool * O) unit) (drop : binding Σ O unit).

  Definition construct (frozen : bool) : binding Σ O result.
  Proof.
    refine {| run := λ src Φ, run alloc frozen (λ out, match out with
    | Raised e => Φ (Raised e)
    | Returned x => run fill (x,src) (λ reply, match reply with
      | Returned _ => run seal (frozen,x) (λ _, Φ (Returned x))
      | Raised e => run drop x (λ _, Φ (Raised e))
      end)
    end) |}.
    iIntros (src Φ Ψ) "H Hk". iApply (run_wand alloc with "H"). iIntros ([x|e]) "H".
    - iApply (run_wand fill with "H"). iIntros ([u|e]) "H".
      + iApply (run_wand seal with "H"). iIntros (_) "H". by iApply "Hk".
      + iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma run_construct frozen src w :
    eligible m base frozen src w ->
    allocation_spec alloc -∗
    consume_spec stream runtime hold (admitted m base) fill -∗
    tracking_spec seal -∗ drop_value_spec runtime hold (release_item stream) drop -∗
    hold src -∗ runtime w None -∗
    run_effect runtime (construct frozen) src (set_call factory frozen (Some src)) w
      (λ out _, hold src ∗ success_refs hold out).
  Proof.
    iIntros (Hbranch) "#Halloc #Hfill #Hseal #Hdrop Hsrc Hw".
    iApply (run_wand alloc with "(Halloc Hw)"). iIntros ([x|e]) "H".
    - iDestruct "H" as (mid Halloc) "[Hx Hw]".
      have Hvalid : admitted m base mid x src.
      { split; [exact (Hbranch x mid Halloc)|by exists frozen,w]. }
      iApply (run_keyed runtime loan loan (admitted m base) (consume stream)
        fill x src x src mid _ Hvalid with "Hfill [Hx] [Hsrc] Hw"); [by iFrame|by iFrame|].
      iIntros ([[]|e] done Hfill) "[_ Hx] [_ Hsrc] Hw".
      + have Hready : ready frozen x done.
        { exists src,w,mid. split; [exact (proj1 Hvalid)|by split]. }
        iApply (run_wand seal with "(Hseal [//] Hx Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hseal) "[Hx Hw]". iExists after. iFrame.
        iPureIntro. apply (ordinary_call _ _ _ _ _ _ _ Hbranch).
        exists (Returned x),mid. split; first done. by exists (Returned tt),done.
      + iApply (run_wand drop with "(Hdrop Hx Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
        iSplit; last done. iPureIntro. apply (ordinary_call _ _ _ _ _ _ _ Hbranch).
        exists (Returned x),mid. split; first done. by exists (Raised e),done.
    - iDestruct "H" as (after Halloc) "[_ Hw]". iExists after. iFrame.
      iSplit; last done. iPureIntro. apply (ordinary_call _ _ _ _ _ _ _ Hbranch).
      by exists (Raised e),after.
  Qed.

  Lemma implement_constructor {V} (denotes : V -> option O -> Prop)
      (owns : O -> O -> iProp Σ) publish frozen :
    eligible_spec frozen -∗ allocation_spec alloc -∗
    consume_spec stream runtime hold (admitted m base) fill -∗
    tracking_spec seal -∗ drop_value_spec runtime hold (release_item stream) drop -∗
    publication_spec runtime hold denotes owns publish -∗
    set_new_spec factory runtime argument frozen
      (owned_binding denotes owns (publish_binding (construct frozen) publish)).
  Proof.
    iIntros "#Hbranch #Halloc #Hfill #Hseal #Hdrop #Hpub !>" (p input w) "(-> & Hsrc & Hwit) Hw".
    iAssert (⌜eligible m base frozen p w⌝)%I as %Hbranch.
    { by iApply ("Hbranch" with "Hwit Hw"). }
    iApply (publish_run runtime hold denotes owns (construct frozen) publish p
      (set_call factory frozen (Some p)) w (λ _ _, argument p (Some p)) with "Hpub").
    iPoseProof (run_construct _ _ _ Hbranch with "Halloc Hfill Hseal Hdrop Hsrc Hw") as "H".
    iApply (run_effect_wand with "H").
    iIntros (out after _) "[Hsrc Hout]". by iFrame.
  Qed.

  Lemma realize_construct frozen :
    realizable alloc -> realizable fill -> realizable seal -> realizable drop ->
    realizable (construct frozen).
  Proof.
    iIntros (Halloc Hfill Hseal Hdrop src Φ) "H".
    iMod (Halloc frozen _ with "H") as ([x|e]) "H".
    - iMod (Hfill (x,src) _ with "H") as ([u|e]) "H".
      + iMod (Hseal (frozen,x) _ with "H") as (_) "H". by iExists (Returned x).
      + iMod (Hdrop x _ with "H") as (_) "H". by iExists (Raised e).
    - by iExists (Raised e).
  Qed.
End Factory.
