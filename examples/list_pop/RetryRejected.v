From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length Effects.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion SizeDispatch ListLength ReserveFields CountWord.
From SnakeEyes.Palladium Require Import Language Sequences ListPop RelativeIndex PopPositionCases
  PopPositionSafety ErrorMapping RetryBehavior RetryTrace ForeignReplay PopObserved SelectedSlot SlotProgram.
From SnakeEyes.Examples.ListPop Require Import Code Hit Fallible
  SelfMeasurement BuiltIn Observation FastAlias ClearReserve ReadBounds UseResult Rejection RejectedLength RetryChecked.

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
  Local Notation high := (upper_half (last_resort interp)).
  Local Notation failure := (Raised fault).
  Local Notation behavior := (retry_behavior x y header target pre post contents limit fault slots
    w n true failure).
  Local Notation run := (paired_retry outside interp effects base x y pre post header w n
    identify exception target contents fault slots fn (reject_call interp)).
  Local Notation active := (SequenceState changed slots).

  (* A failed second update and failure of the selected sq_length
     both indicate MemoryError and can both take six Palladium steps.
     Only the latter follows commitment and includes a method run. *)
  Definition retry_rejection p v : iProp Σ :=
    (receiver p x ∗ high ∗ ⌜behavior⌝ ∗ ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
      ∃ pool, let e := selected_error interp pool in
        (⌜run 6 failure w⌝ ∗ observed w x header items (Some e)) ∨
        (∃ steps, ⌜steps = 6%nat ∨ steps = 9%nat⌝ ∗ ⌜run steps failure changed⌝ ∗
          ⌜effective_slot active y = Some RaisingLength⌝ ∗
          ⌜slot_trace limit fault RaisingLength y active failure active 3⌝ ∗
          observed changed x header remaining (Some e)))%I.

  Theorem wp_retry_rejected client retry clear pop measure dec env table p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    i = Z.of_nat (length pre) -> live (sequence_heap w) fault ->
    (∀ pool, identify w (selected_error interp pool) = fault) ->
    (∀ pool, identify changed (selected_error interp pool) = fault) ->
    slots !! class = Some RaisingLength -> val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗
    program pop dec -∗ reject_entries o g d env measure fn -∗
    methods SeqMethods (ptr class) table -∗ method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗ high -∗
    WP call_index client p iv {{ retry_rejection p }}.
  Proof.
    iIntros (Hsigned Hsame Hpositive Hrow Hother Hindex Hfault Hmap Hcommitted Hslot Hi)
      "Hclient Hretry Hclear Hprog Hentries Hmethods Hmethod Hp Hw Hhigh".
    have Hselected := selected_payload x y header target pre post contents w Hother.
    iPoseProof (measure_reject_on token γ η ptr outside resident o g d t interp cls mt
      env table fn measure class (popped y w changed) w with "Hentries Hmethods Hmethod")
      as "Hmeasure".
    { intros z mid (_ & [= ->] & ->). by exists chosen.1, chosen.2. }
    have Hagree : agrees_after_pop x y pre post header w identify target contents fault slots
      fn (reject_call interp) failure.
    { intros _. split; first by rewrite /row_length Hslot.
      intros out after (pool & -> & ->). by rewrite /identify_result Hcommitted. }
    iPoseProof (wp_checked_retry token γ η ptr outside resident o g d t interp cls mt
      effects base x y pre post header w n identify exception target contents fault slots fn
      RaisingLength (reject_call interp) failure client retry clear pop measure dec p iv
      Hsigned Hsame Hpositive Hrow Hother Hindex Hfault Hmap Hslot Hagree Hi
      with "Hclient Hretry Hclear Hprog Hmeasure Hp Hw Hhigh") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & [H|H])".
    - iDestruct "H" as (pool) "($ & Hrun & Hw)".
      iExists pool. iLeft. iFrame "Hrun". by iApply (observe_row with "Hw").
    - iDestruct "H" as (steps out Hsteps Hv (pool & -> & _) (Heffective & Htrace & _))
        "[Hrun Hw]".
      iSplit; first done. iExists pool. iRight. iExists steps. iFrame "Hrun".
      iSplit; first done. iSplit; first done. iSplit; first done.
      iApply (observe_row with "Hw"). by rewrite /changed_world /put_payload /= lookup_insert_eq.
  Qed.
End Retry.
