From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion SizeDispatch ListLength ReserveFields CountWord.
From SnakeEyes.Palladium Require Import Language Sequences ListPop RelativeIndex PopPositionCases
  PopPositionSafety ErrorMapping RetryBehavior RetryTrace ForeignReplay.
From SnakeEyes.Examples.ListPop Require Import Code Hit Protected MeasuredMethod Fallible
  ReserveModel RetryCall SelfMeasurement BuiltIn Observation FastAlias Method ClearReserve.

Section Retry.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation protected := (protected_effects outside effects).
  Local Notation model := (reserve_slices interp protected base).
  Local Notation release := (λ z (_ : option loc), on_item_release protected z).
  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.

  Variable target : sequence_header Id.
  Variable contents : list Id.
  Variable fault : Id.
  Variable slots : gmap Id length_slot.
  Variable fn : addr.
  Local Notation chosen := (selected_row x y header target pre post contents).
  Local Notation count := (Z.of_nat (length chosen.2)).
  Local Notation class := (sequence_class chosen.1).
  Local Notation remaining := (pre ++ post)%list.
  Local Notation observed := (observed_row token γ η ptr outside resident reserve).
  Local Notation limit := (max_int ssize_t).
  Local Notation behavior := (retry_behavior x y header target pre post contents limit fault slots
    w n true (Returned count)).
  Local Notation high := (upper_half (last_resort interp)).
  Local Notation replay := (replay_measurement identify limit (class_slot class fn) no_missing
    builtin_list (delete_selected model release) (read_selected model) exception n x w).

  (* The runs agree on both the number of visits and the resulting
     store. The execution time is measured in Palladium steps. *)
  Definition retry_match steps out after :=
    replay steps out after ∧
    retry_measurement limit fault true x (SequenceState w slots) n steps out
      (SequenceState after slots).

  Definition retry_result p v : iProp Σ :=
    (receiver p x ∗ high ∗ ⌜behavior⌝ ∗
      ((∃ pool, let e := selected_error interp pool in
        ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
        ⌜retry_match 6 (Raised fault) w⌝ ∗ observed w x header items (Some e)) ∨
       (∃ steps, ⌜steps = 6%nat ∨ steps = 9%nat⌝ ∗ ⌜val_to_Z v ssize_t = Some count⌝ ∗
        ⌜retry_match steps (Returned count) changed⌝ ∗
        (observed changed x header remaining None ∧ observed changed y chosen.1 chosen.2 None))))%I.

  (* Every final resize error must represent the same abstract fault.
     The first error is cleared and need not escape the frame. *)
  Theorem wp_retry_stored client retry clear pop measure dec env helpers table p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    i = Z.of_nat (length pre) -> live (sequence_heap w) fault ->
    (∀ pool, identify w (selected_error interp pool) = fault) ->
    slots !! class = Some StoredLength -> val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗
    program pop dec -∗ list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr class) table -∗ method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗ high -∗
    WP call_index client p iv {{ retry_result p }}.
  Proof.
    iIntros (Hsigned Hsame Hpositive Hrow Hother Hindex Hfault Hmap Hslot Hi)
      "Hclient Hretry Hclear Hprog Hentries Hmethods Hmethod Hp Hw Hhigh".
    iDestruct (position_snapshot token γ η ptr outside resident reserve x y pre post
      header w target contents Hrow Hother with "Hw") as %(Hclosed & Hconsistent & Hbound).
    have Hbehavior : behavior by apply retry_stored.
    have Hselected := selected_payload x y header target pre post contents w Hother.
    have Hlookup : class_slot class fn changed y = Some fn
      by rewrite /class_slot Hselected decide_True.
    iPoseProof (measure_stored token γ η ptr outside resident reserve env helpers measure
      table fn class (popped y w changed) w with "Hentries Hmethods Hmethod") as "Hmeasure".
    { intros z mid (_ & [= ->] & ->). by exists chosen.1, chosen.2. }
    iPoseProof (wp_retry_call token γ η ptr outside resident o g d t interp cls mt
      effects base x y pre post header w n identify exception (class_slot class fn) no_missing
      builtin_list fn client retry clear pop measure dec p iv Hsigned Hsame Hpositive Hrow Hindex Hlookup Hi
      with "Hclient Hretry Hclear Hprog Hmeasure Hp Hw Hhigh") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)". iSplit; first done.
    destruct Hbehavior as (_ & _ & Hexact). iDestruct "H" as "[H|H]".
    - iDestruct "H" as (pool Hv Hrun) "Hw". iLeft. iExists pool.
      iSplit; first done. iSplit; last by iApply (observe_row with "Hw").
      rewrite Hmap in Hrun. iPureIntro. split; first done. apply Hexact. by right.
    - iDestruct "H" as (steps out after Hsteps Hv (k & Hview & -> & ->) Hrun) "Hw".
      have Hlen := selected_count x y pre post header w target contents k Hother Hview.
      iRight. iExists steps. iSplit; first done. iSplit; first by rewrite -Hlen.
      iSplit; last by iApply (selected_loans with "Hw").
      iPureIntro. split; first by rewrite -Hlen. apply Hexact. left. split; last done.
      by destruct Hsteps as [-> | ->]; [left|right].
  Qed.
End Retry.
