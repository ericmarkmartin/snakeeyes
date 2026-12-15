From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Length LengthHint Indexed
  Collections WithIterator SequenceIterator.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods RootedOperation
  LengthConversion Realization RealizeEffects OnError WithIterator LengthHint.

Section Build.
  Context {Σ : gFunctors} {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation get := (get_stream m).
  Local Notation hints_for k := (LengthHint.estimate (hints m) (initial_size m k)).
  Local Notation release := (release_hint (hints m)).
  Local Notation len := (length_value maximum).
  Local Notation result := (api_result O E).
  Local Notation no_ref := (λ _ : unit, emp%I).
  Local Notation refs := (success_refs hold).
  Variable open_it : binding Σ O result.
  Variable snapshot : binding Σ O M.
  Variable predict : array_kind -> binding Σ O (api_result len E).
  Variable reserve : binding Σ unit result.
  Variable push : O -> binding Σ (O * M * len) (api_result unit E).
  Variable tuples : binding Σ (O * unit * len) result.
  Variable drop : binding Σ O unit.

  Definition reserve_spec :=
    (□ ∀ w, runtime w None -∗ run_effect runtime reserve tt (new_list m) w
      (λ r _, refs r))%I.
  Definition push_spec :=
    (□ ∀ dst, worker_spec runtime hold get (next_slot m) (hints_for ListPayload)
      (extend m dst) (allocated m dst) (hold dst) no_ref (push dst))%I.
  Definition tuple_spec :=
    worker_spec runtime hold get dynamic (hints_for TuplePayload)
      (tuple_worker m) (λ _ _, True) emp%I hold tuples.
  Local Notation acquire := (rooted_operation runtime hold get open_it).
  Local Notation save := (capture_spec runtime hold (next_slot m) snapshot).
  Local Notation cleanup := (drop_value_spec runtime hold release drop).
  Local Notation guess k := (hint_spec (hints m) (initial_size m k) runtime hold (predict k)).

  Definition no_capture : binding Σ O unit.
  Proof.
    refine {| run := λ _ Φ, Φ tt |}. iIntros (it Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Definition tuple_entry :=
    WithIterator.entry open_it no_capture (predict TuplePayload) tuples drop.
  Definition loop dst :=
    WithIterator.entry open_it snapshot (predict ListPayload) (push dst) drop.
  Definition finish src := dependent_binding (λ dst,
    chain_binding (reindex_binding (loop dst) (λ _ : O, src))
      (pure_binding (λ _ : unit, dst))).
  Definition list_entry :=
    dependent_binding (λ src, chain_binding (reindex_binding reserve (λ _ : O, tt))
      (on_error_binding (finish src) drop)).
  Definition entry kind :=
    match kind with ListPayload => list_entry | TuplePayload => tuple_entry end.

  Lemma tuple_ok :
    acquire -∗ guess TuplePayload -∗ tuple_spec -∗ cleanup -∗
    rooted_operation runtime hold (as_tuple m) tuple_entry.
  Proof.
    iIntros "#Hopen #Hhint #Htuple #Hdrop !>" (src w) "Hsrc Hw".
    iPoseProof (WithIterator.run_entry runtime hold get dynamic (hints_for TuplePayload)
      (tuple_worker m) release (λ _ _, True) emp%I hold open_it no_capture
      (predict TuplePayload) tuples drop src w I with
      "Hopen [] Hhint Htuple Hdrop Hsrc [] Hw") as "H".
    - iIntros "!>" (it mid) "Hit Hw". by iFrame.
    - done.
    - iApply (run_effect_wand with "H"). by iIntros (out last _) "[$ [_ $]]".
  Qed.

  Definition returns dst (out : result) : Prop :=
    match out with Returned x => x = dst | Raised _ => True end.
  Local Notation done_rel dst src := (chain (fill m dst src) (λ _, succeed dst)).

  Lemma finish_ok dst src w :
    allocated m dst src w ->
    acquire -∗ save -∗ guess ListPayload -∗ push_spec -∗ cleanup -∗
    hold src -∗ hold dst -∗ runtime w None -∗
    run_effect runtime (finish src) dst (done_rel dst src) w
      (λ r _, hold dst ∗ hold src ∗ ⌜returns dst r⌝).
  Proof.
    iIntros (Hvalid) "#Hopen #Hsave #Hhint #Hpush #Hdrop Hsrc Hdst Hw".
    iPoseProof (WithIterator.run_entry runtime hold get (next_slot m) (hints_for ListPayload)
      (extend m dst) release (allocated m dst) (hold dst) no_ref open_it snapshot
      (predict ListPayload) (push dst) drop src w Hvalid with
      "Hopen Hsave Hhint Hpush Hdrop Hsrc Hdst Hw") as "H".
    iApply (run_chain runtime (loop dst) (pure_binding (λ _ : unit, dst)) src
      (fill m dst src) (λ _, succeed dst) w _ _ with "H []").
    - iIntros (e mid _) "(Hsrc & Hdst & _)". by iFrame.
    - iIntros ([] mid _) "(Hsrc & Hdst & _) Hw". iExists mid. by iFrame.
  Qed.

  Lemma list_ok :
    acquire -∗ save -∗ guess ListPayload -∗ reserve_spec -∗ push_spec -∗ cleanup -∗
    rooted_operation runtime hold (as_list m) list_entry.
  Proof.
    iIntros "#Hopen #Hsave #Hhint #Hreserve #Hpush #Hdrop !>" (src w) "Hsrc Hw".
    iPoseProof ("Hreserve" $! w with "Hw") as "H".
    iPoseProof (run_effect_frame _ _ _ _ _ _ (hold src) with "Hsrc H") as "H".
    iApply (run_chain runtime reserve (on_error_binding (finish src) drop) tt
      (new_list m) (populate m src) w _ _ with "H []").
    - by iIntros (e mid _) "$".
    - iIntros (dst mid Hnew) "[Hsrc Hdst] Hw".
      have Hvalid : allocated m dst src mid by exists w.
      iPoseProof (finish_ok dst src mid Hvalid with
        "Hopen Hsave Hhint Hpush Hdrop Hsrc Hdst Hw") as "H".
      iPoseProof (run_on_error runtime hold release (finish src) drop dst
        (done_rel dst src) mid (λ r, hold src ∗ ⌜returns dst r⌝)%I with "Hdrop H") as "H".
      iApply (run_effect_wand with "H"). iIntros ([x|e] last _) "(Hdst & Hsrc & %Hr)".
      + change (x = dst) in Hr. subst x. by iFrame.
      + by iFrame.
  Qed.

  Lemma implementation :
    acquire -∗ save -∗ (□ ∀ kind, guess kind) -∗ reserve_spec -∗ push_spec -∗
    tuple_spec -∗ cleanup -∗
    □ ∀ kind, rooted_operation runtime hold (collect_iterator m kind) (entry kind).
  Proof.
    iIntros "#Hget #Hsave #Hhint #Hreserve #Hpush #Htuple #Hdrop !>" ([]).
    - iApply (list_ok with "Hget Hsave Hhint Hreserve Hpush Hdrop").
    - iApply (tuple_ok with "Hget Hhint Htuple Hdrop").
  Qed.

  Lemma realize_entry :
    realizable open_it -> realizable snapshot -> (∀ kind, realizable (predict kind)) ->
    realizable reserve -> (∀ dst, realizable (push dst)) -> realizable tuples ->
    realizable drop -> ∀ kind, realizable (entry kind).
  Proof.
    intros Hopen Hsave Hpredict Hreserve Hpush Htuples Hdrop [|].
    - change (realizable list_entry). unfold list_entry.
      apply realize_dependent. intros src. apply realize_chain.
      + apply realize_reindex. exact Hreserve.
      + apply realize_on_error; last exact Hdrop. unfold finish.
        apply realize_dependent. intros dst. apply realize_chain; last apply realize_pure.
        apply realize_reindex. exact (WithIterator.realize_entry open_it snapshot
          (predict ListPayload) (push dst) drop Hopen Hsave (Hpredict _) (Hpush _) Hdrop).
    - refine (WithIterator.realize_entry open_it no_capture (predict TuplePayload)
        tuples drop Hopen _ (Hpredict _) Htuples Hdrop).
      iIntros (it Φ) "H". by iExists tt.
  Qed.
End Build.
