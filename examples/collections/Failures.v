From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Collections
  SequenceIterator HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource
  ArrayExecution ArrayAvailable ArrayResize ArraySchedule ArrayAbort ArrayFailure.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Iteration Finite.

Section Failures.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.


  Definition forecast_post f n k (xs : list obj) v : iProp Σ :=
    match forecast f n k (length xs) with
    | Some e => (⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ after, runtime after (Some e) ∗
        ⌜cancelled f n k xs e after⌝)%I
    | None => (∃ dst after, optional_ref owned (Some dst) v ∗ runtime after None ∗
        ⌜Indexed.contents (arrays (profile base f n)) k after dst = Some xs ∧
          input after = [] ∧ kept after = xs⌝)%I
    end.

  (* Forecasts use sizes alone. In particular, selecting a failing
     allocator still permits success if its request is never issued. *)
  Lemma wp_forecast f n k client api q xs :
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base f n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ forecast_post f n k xs v }}.
  Proof.
    iIntros "Hfn Hapi Hq Hw".
    iPoseProof (wp_finite base runtime receiver owned f n k client api q (start xs)
      (safe_start xs) with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    rewrite /forecast_post. destruct (forecast f n k (length xs)) as [e|] eqn:Hforecast.
    - destruct (initial_failure _ _ _ _ _ Hforecast) as (after & Hrun & Hstop).
      iEval (rewrite Hrun) in "H". iDestruct "H" as "[$ Hw]". iExists after. by iFrame.
    - destruct (no_failure f n k (start xs) base Hforecast)
        as (dst & after & Hrun & Hout & He & Hkept).
      change (kept after = xs ++ []) in Hkept. rewrite app_nil_r in Hkept.
      iExists dst,after. iEval (rewrite Hrun) in "H".
      iDestruct "H" as "[$ $]". iPureIntro. split; first exact Hout. done.
  Qed.

  Lemma wp_excess f n k client api q xs x rest :
    blocks f Grow = true -> length xs = slots k n ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base f n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start (xs ++ x :: rest)) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, runtime after (Some Overflow) ∗
      ⌜output after = None ∧ kept after = saved_prefix f xs ∧
        input after = rest ∧ drops (events after) = [(x,Overflow)]⌝ }}.
  Proof.
    iIntros (Hblock Hsize) "Hfn Hapi Hq Hw".
    iPoseProof (wp_forecast f n k client api q (xs ++ x :: rest)
      with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite /forecast_post (growth_fault f n k xs x rest Hblock Hsize)) in "H".
    iDestruct "H" as "[$ H]". iDestruct "H" as (after) "[Hw %Hstop]".
    iExists after. iFrame. iPureIntro. exact (growth_outcome _ _ _ _ _ _ _ Hblock Hsize Hstop).
  Qed.

  Lemma wp_exhausted f n k client api q xs e :
    blocks f Grow = false -> forecast f n k (length xs) = Some e ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base f n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, runtime after (Some e) ∗
      ⌜output after = None ∧ kept after = saved_prefix f xs ∧
        input after = [] ∧ drops (events after) = []⌝ }}.
  Proof.
    iIntros (Hblock Hforecast) "Hfn Hapi Hq Hw".
    iPoseProof (wp_forecast f n k client api q xs with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite /forecast_post Hforecast) in "H".
    iDestruct "H" as "[$ H]". iDestruct "H" as (after) "[Hw %Hstop]".
    iExists after. iFrame. iPureIntro. exact (exhausted_outcome _ _ _ _ _ _ Hblock Hstop).
  Qed.

  Lemma wp_read_error n k client api q xs :
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base EndError n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, runtime after (Some Other) ∗
      ⌜output after = None ∧ kept after = [] ∧
        input after = [] ∧ drops (events after) = []⌝ }}.
  Proof. exact (wp_exhausted EndError n k client api q xs Other eq_refl eq_refl). Qed.

  Lemma wp_trim_error f n k client api q xs amount :
    blocks f Trim = true ->
    ArrayCapacity.before_finish k (capacity_after k (slots k n) 0 (length xs)) (length xs) =
      Some amount ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base f n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, runtime after (Some Overflow) ∗
      ⌜output after = None ∧ kept after = saved_prefix f xs ∧
        input after = [] ∧ drops (events after) = []⌝ }}.
  Proof.
    intros Hblock Hrequest. apply wp_exhausted.
    - by destruct f as [| |[|]|[|]].
    - exact (trim_fault f n k _ _ Hblock Hrequest).
  Qed.
End Failures.
