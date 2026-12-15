From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListGrowth ListResizeFrame ListResizeCheck
  ListResizeTarget ListGrowthRound ListResize ListSlots ListAppendFull.

Local Open Scope Z_scope.

(* Shrinking unused capacity is safe whenever the requested allocation
   still holds every initialized pointer. The common prefix of the old
   and new blocks includes that entire region. *)
Lemma resized_list_contents xs cap old m data :
  list_contents xs cap old -> Z.of_nat (length xs) ≤ m ->
  resized (max_int i64) old (m*8) data -> list_contents xs m (Some data).
Proof.
  intros [Hcap Hold] Hm [_ [Hlen Hbefore]]. split; first done. split; first done.
  destruct old as [before|]; last by destruct Hold as [-> _]; exists data.
  destruct Hold as [Hbytes [tail ->]].
  unfold prefix_preserved in Hbefore.
  apply (f_equal (take (length (list_bytes xs)))) in Hbefore.
  have Hmin : (length (list_bytes xs) ≤ Nat.min (length (list_bytes xs ++ tail)) (length data))%nat.
  { rewrite length_app !list_bytes_length. lia. }
  rewrite !take_take (Nat.min_l _ _ Hmin) in Hbefore.
  rewrite take_app_length in Hbefore.
  exists (drop (length (list_bytes xs)) data).
  rewrite -{1}(take_drop (length (list_bytes xs)) data). by rewrite -Hbefore.
Qed.

Section ListReallocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma resize_choice_from_memory e base n target cap xs (R S : iProp Σ) :
    Z.of_nat (length xs) ≤ target -> 0 < target ≤ max_int i64 ->
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    list_slots token base xs cap -∗ (resize_report e R ∧ S) -∗
    resize_target_request e base n target cap (list_slots token base xs cap ∗ R)
      (λ fresh, list_slots token fresh xs (resize_capacity n target cap) ∗ S)%I.
  Proof.
    iIntros (Hn Hx) "#Hapi Hslots Hcase".
    rewrite /resize_target_request /resize_capacity.
    destruct (keeps_storage cap target) eqn:Hkeep.
    { iDestruct "Hcase" as "[_ HS]". by iFrame. }
    rewrite /resize_request.
    destruct (decide (fits_slots (chosen_slots n target))) as [Hfit|Hbig].
    - iIntros (v Hv). iDestruct "Hslots" as (old Hbefore) "Hold".
      iPoseProof ("Hapi" $! base v old (chosen_slots n target*8)%Z with "[] Hold") as "Hcall";
        first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (fresh Hr) "[[-> Hold]|Hnew]".
      + iExists NULL_loc. iSplit; first done.
        rewrite /resize_effect decide_True; last done.
        iDestruct "Hcase" as "[Hreport _]". iApply (wp_wand with "Hreport").
        iIntros (ignored) "HR". iFrame "HR". iExists old. by iFrame.
      + iDestruct "Hnew" as (data [Hnz Hresize]) "[Hticket Hdata]".
        iExists fresh. iSplit; first done. rewrite /resize_effect decide_False; last done.
        iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#Hfresh". iFrame "Hfresh".
        have Hroom := chosen_slots_room n target Hx.
        have Hcontents := resized_list_contents _ _ _ (chosen_slots n target) _ Hbefore ltac:(lia) Hresize.
        iDestruct "Hcase" as "[_ HS]". iFrame "HS".
        iExists (Some data). iSplit; first done. by iFrame.
    - iDestruct "Hcase" as "[Hreport _]". iApply (wp_wand with "Hreport").
      iIntros (ignored) "HR". by iFrame.
  Qed.

  Lemma resize_target_from_memory e base target cap xs (R S : iProp Σ) :
    Z.of_nat (length xs) ≤ target -> 0 < target ≤ max_int i64 ->
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    list_slots token base xs cap -∗ (resize_report e R ∧ S) -∗
    target_request e base target cap (list_slots token base xs cap ∗ R)
      (λ fresh, list_slots token fresh xs (adjusted_capacity target cap) ∗ S)%I.
  Proof.
    intros Hn Hx.
    have Hreq := resize_choice_from_memory e base target target cap xs R S Hn Hx.
    rewrite /resize_target_request /resize_capacity (chosen_slots_small target target Hx ltac:(lia)) in Hreq.
    exact Hreq.
  Qed.

  Lemma resize_step_from_memory e base n cap xs (R S : iProp Σ) :
    n = Z.of_nat (length xs) -> 0 < n+1 ≤ max_int i64 ->
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    list_slots token base xs cap -∗ (resize_report e R ∧ S) -∗
    resize_step_request e base n cap (list_slots token base xs cap ∗ R)
      (λ fresh, list_slots token fresh xs (inserted_capacity n cap) ∗ S)%I.
  Proof.
    intros Hn Hx. exact (resize_target_from_memory e base (n+1) cap xs R S ltac:(lia) Hx).
  Qed.

  (* The two alternatives can use the same linear state. The diagnostic
     runs only on failure. On success the old bytes become the prefix
     of the new allocation, even when the allocator moves the block. *)
  Lemma resized_list_from_memory e base n xs q (R S : iProp Σ) :
    n = Z.of_nat (length xs) -> 0 < n+1 ≤ max_int i64 ->
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    list_slots token base xs n -∗ (resize_report e R ∧ S) -∗
    resized_list e base n (list_slots token base xs n ∗ R)
      (λ fresh, (fresh offset{void*}ₗ n) ↦ val_of_loc q -∗
        list_slots token fresh (xs ++ [q]) (grown_slots (n+1)) ∗ S).
  Proof.
    iIntros (Hn Hx) "#Hapi Hslots Hcase".
    iPoseProof (resize_step_from_memory e base n n xs R S Hn Hx
      with "Hapi Hslots Hcase") as "Hrequest".
    iEval (rewrite /resize_step_request /inserted_capacity full_reallocates) in "Hrequest".
    iApply (resize_request_mono with "Hrequest []"). iSplit; first by iIntros "$".
    iIntros (fresh) "[Hslots HS]".
    have Hroom : n < grown_slots (n+1).
    { destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & ?). lia. }
    iDestruct (list_slots_next _ _ _ _ q with "Hslots") as "[Hslot Hclose]"; first lia.
    rewrite Hn. iFrame "Hslot". iIntros "Hq". iFrame "HS". by iApply "Hclose".
  Qed.
End ListReallocation.
