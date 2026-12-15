From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Runtime Require Import Ssize Length ContainerSize.
Require SnakeEyes.Runtime.GraphTuple.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReservePool ListRuntime ListAllocation ListSizeApi ListLength SizeDispatch.
From SnakeEyes.Palladium Require Import Sequences ListPop PopPositionCases PopPositionSafety PopCases.
From SnakeEyes.Examples.ListPop Require Import SelfMeasurement Hit BuiltIn Observation FastRead FastPosition.

Section Alias.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable cap n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (Z.of_nat (length pre)).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation first := (popped y w changed).
  Variable target : sequence_header Id.
  Variable contents : list Id.
  Variable fault : Id.
  Variable slots : gmap Id length_slot.
  Local Notation chosen := (selected_row x y header target pre post contents).
  Local Notation count := (Z.of_nat (length chosen.2)).
  Local Notation remaining := (pre ++ post)%list.
  Local Notation class := (sequence_class chosen.1).
  Local Notation observed := (observed_row token γ η ptr outside resident reserve changed).
  Local Notation limit := (max_int ssize_t).
  Local Notation report := (pop_report x y limit fault header target contents slots false items n).
  Local Notation checked := (position_execution x y header target pre post contents limit fault slots w n).

  (* Establish the numeric bound before calling the allocator. On
     rollback there is no successful length computation to inspect. *)
  Lemma position_snapshot :
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    runtime w None -∗
    ⌜heap_closed (sequence_heap w) ∧ consistent w ∧ (count ≤ limit)%Z⌝.
  Proof.
    iIntros (Hrow Hother) "Hw".
    iAssert (⌜heap_closed (sequence_heap w) ∧ consistent w⌝)%I as %[Hclosed Hconsistent].
    { iDestruct "Hw" as (roots pool _) "((%Hc & Hstore & _) & _)".
      iDestruct (store_closed with "Hstore") as %Hclosed. done. }
    iSplit; first done. iSplit; first done.
    rewrite /selected_row. destruct (decide (x = y)) as [Heq|Hne].
    - have Hitems : storage_contents ListPayload w x = Some items
        by rewrite /storage_contents Hrow /= initialized_full.
      iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
        as %(m & _ & Hlen).
      have Hbound : (Z.of_nat (length items) ≤ limit)%Z
        by rewrite -Hlen; apply (proj2 (ssize_range _)).
      iPureIntro. cbn [snd]. rewrite !length_app length_cons in Hbound. rewrite length_app. lia.
    - have Hitems : storage_contents ListPayload w y = Some contents
        by rewrite /storage_contents Hother //= initialized_full.
      iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
        as %(m & _ & Hlen).
      iPureIntro. cbn [snd]. rewrite -Hlen. apply (proj2 (ssize_range _)).
  Qed.

  Lemma selected_count k :
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    list_size_view ListItems changed y = Some k -> length_Z k = count.
  Proof.
    intros Hother. have Hselected := selected_payload x y header target pre post contents w Hother.
    rewrite /list_size_view /storage_contents Hselected /= initialized_full /= /GraphTuple.checked_count.
    destruct (decide _); last done. by intros [= <-].
  Qed.

  Lemma selected_loans :
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    runtime changed None -∗
    observed x header remaining None ∧ observed y chosen.1 chosen.2 None.
  Proof.
    iIntros (Hother) "Hw".
    iSplit; iApply (observe_row with "Hw").
    - by rewrite /changed_world /put_payload /= lookup_insert_eq.
    - by apply selected_payload.
  Qed.

  (* The two rows are alternative loans from one physical world. In
     particular, an alias never yields a second ownership token. *)
  Definition alias_result p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some count⌝ ∗
      ⌜report = Some [(Returned count,remaining)]⌝ ∗ ⌜checked⌝ ∗
      (observed x header remaining None ∧ observed y chosen.1 chosen.2 None))%I.

  Hypothesis Hfixed : fixed_blocks token (cap * 8).
  Hypothesis Hkeep : keep_position cap (length items).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hother : x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents).
  Hypothesis Hindex : pop_index (length items) n = i.
  Hypothesis Houtside : (0 < outside y)%nat.
  Hypothesis Hsame : ∀ s, on_item_release effects y s s.
  Hypothesis Hfault : live (sequence_heap w) fault.
  Hypothesis Hmethod : slots !! class = Some StoredLength.

  Theorem wp_position_length client measure env helpers table fn p iv :
    val_to_Z iv ssize_t = Some n ->
    generated_calls client measure -∗ list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr class) table -∗ method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗ WP call_index client p iv {{ alias_result p }}.
  Proof.
    iIntros (Hi) "Hcalls Hentries Hmethods Hmethod Hp Hw".
    iDestruct (position_snapshot Hrow Hother with "Hw") as %(Hclosed & Hconsistent & Hbound).
    have Hselected := selected_payload x y header target pre post contents w Hother.
    iPoseProof (measure_stored token γ η ptr outside resident reserve env helpers measure
      table fn class first w with "Hentries Hmethods Hmethod") as "Hmeasure".
    { intros z mid (_ & [= ->] & ->). by exists chosen.1, chosen.2. }
    iPoseProof (wp_position_measure token γ η ptr outside resident reserve effects x y pre post
      header w cap n Hfixed Hkeep Hrow Hindex fn class builtin_list client measure p iv
      Houtside Hsame Hi with "Hcalls Hmeasure Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hv Huse) "Hw".
    destruct Huse as (r & mid & (_ & -> & ->) & seen & Hcall & _ & Hstable).
    specialize (Hstable Houtside). subst after.
    have Hslot : class_slot class fn changed y = Some fn
      by rewrite /class_slot Hselected decide_True.
    destruct (known_slot Hslot Hcall) as (k & Hview & -> & ->).
    have Hlen := selected_count k Hother Hview.
    iSplit; first by rewrite -Hlen.
    iSplit; first by iPureIntro; apply position_stored.
    iSplit; first by iPureIntro; apply checked_position.
    by iApply (selected_loans with "Hw").
  Qed.
End Alias.
