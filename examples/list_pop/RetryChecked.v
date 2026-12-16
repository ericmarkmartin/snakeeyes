From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length Effects.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion ReserveFields CountWord.
From SnakeEyes.Palladium Require Import Language Sequences ListPop RelativeIndex PopPositionCases
  PopPositionSafety ErrorMapping RetryBehavior RetryTrace ForeignReplay PopObserved SelectedSlot.
From SnakeEyes.Examples.ListPop Require Import Code Hit Protected Fallible
  ReserveModel RetryCall SelfMeasurement FastAlias Method ClearReserve ReadBounds UseResult.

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
  Local Notation limit := (max_int ssize_t).
  Variable slot : length_slot.
  Variable invoke : addr -> Id -> effect (sequence_world Id) (length_value limit) loc.
  Variable result : outcome Id.
  Local Notation owned := (tested_reference γ ptr).
  Local Notation behavior := (retry_behavior x y header target pre post contents limit fault slots
    w n true result).
  Local Notation high := (upper_half (last_resort interp)).
  Local Notation replay := (replay_measurement identify limit (class_slot class fn) no_missing
    invoke (delete_selected model release) (read_selected model) exception n x w).
  Local Notation implementation :=
    (selected_method limit fault (SequenceState changed slots) y slot result).

  (* Compare the machine instantiated with the concrete operations
     with the checked abstract program. A committed path also produces
     a separate execution of the selected named method body. *)
  Definition paired_retry steps out after :=
    replay steps out after ∧
    retry_measurement limit fault true x (SequenceState w slots) n steps out
      (SequenceState after slots).

  Definition checked_result p v : iProp Σ :=
    (receiver p x ∗ high ∗ ⌜behavior⌝ ∗
      ((∃ pool, let e := selected_error interp pool in
        ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
        ⌜paired_retry 6 (Raised fault) w⌝ ∗ runtime w (Some e)) ∨
       (∃ steps out, ⌜steps = 6%nat ∨ steps = 9%nat⌝ ∗ ⌜size_encoding v out⌝ ∗
        ⌜invoke fn y changed out changed⌝ ∗ ⌜implementation⌝ ∗
        ⌜paired_retry steps result changed⌝ ∗ runtime changed (Effects.pending out))))%I.

  (* Agreement is needed only for the selected class after deletion.
     Its method may return a number or raise, preserving this world.
     Reentrant methods with other state transitions still use RetryCall. *)
  Definition agrees_after_pop :=
    (count ≤ limit)%Z ->
    row_length limit fault slots chosen.1 chosen.2 = result ∧
    (∀ out after, invoke fn y changed out after ->
      after = changed ∧ length_result (identify_result identify after out) = result).

  Theorem wp_checked_retry client retry clear pop measure dec p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    i = Z.of_nat (length pre) -> live (sequence_heap w) fault ->
    (∀ pool, identify w (selected_error interp pool) = fault) ->
    slots !! class = Some slot -> agrees_after_pop -> val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗
    program pop dec -∗
    measure_on runtime owned (class_slot class fn) no_missing invoke (popped y w changed) w measure -∗
    receiver p x -∗ runtime w None -∗ high -∗
    WP call_index client p iv {{ checked_result p }}.
  Proof.
    iIntros (Hsigned Hsame Hpositive Hrow Hother Hindex Hfault Hmap Hslot Hagree Hi)
      "Hclient Hretry Hclear Hprog Hmeasure Hp Hw Hhigh".
    iDestruct (position_snapshot token γ η ptr outside resident reserve x y pre post
      header w target contents Hrow Hother with "Hw") as %(Hclosed & Hconsistent & Hbound).
    destruct (Hagree Hbound) as [Hresult Hcall].
    have Hbehavior : behavior by rewrite -Hresult; apply checked_retry.
    have Hbody : implementation by rewrite -Hresult; apply method_after_pop.
    have Hselected := selected_payload x y header target pre post contents w Hother.
    have Hlookup : class_slot class fn changed y = Some fn
      by rewrite /class_slot Hselected decide_True.
    iPoseProof (wp_retry_call token γ η ptr outside resident o g d t interp cls mt
      effects base x y pre post header w n identify exception (class_slot class fn) no_missing
      invoke fn client retry clear pop measure dec p iv Hsigned Hsame Hpositive Hrow Hindex Hlookup Hi
      with "Hclient Hretry Hclear Hprog Hmeasure Hp Hw Hhigh") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)". iSplit; first done.
    destruct Hbehavior as (_ & _ & Hexact). iDestruct "H" as "[H|H]".
    - iDestruct "H" as (pool Hv Hrun) "Hw". iLeft. iExists pool. iFrame "Hw".
      iSplit; first done. rewrite Hmap in Hrun.
      iPureIntro. split; first done. apply Hexact. by right.
    - iDestruct "H" as (steps out after Hsteps Hv Hinvoke Hrun) "Hw".
      destruct (Hcall _ _ Hinvoke) as [-> Hres]. rewrite Hres in Hrun.
      iRight. iExists steps, out. iFrame "Hw".
      iSplit; first done. iSplit; first done. iSplit; first done. iSplit; first done.
      iPureIntro. split; first done. apply Hexact. left. split; last done.
      by destruct Hsteps as [-> | ->]; [left|right].
  Qed.
End Retry.
