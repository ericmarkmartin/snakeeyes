From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListSetWrite ListRegion
  MemMoveModel MemMoveApi.

Local Open Scope Z_scope.

Definition tail_bytes (post : list loc) := Z.of_nat (length post) * 8.
Definition list_move_call (api base : loc) (i : Z) (nv : val) (left : bool) :=
  let first := base offset{void*}ₗ i in
  let second := base offset{void*}ₗ (i+1) in
  Call (Val api) [Val (if left then first else second);
    Val (if left then second else first); Val nv].

Lemma tail_bytes_length post : Z.of_nat (length (list_bytes post)) = tail_bytes post.
Proof. rewrite /tail_bytes list_bytes_length. lia. Qed.

Section Move.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_list_move_left api base pre y post cap nv :
    val_to_Z nv u64 = Some (tail_bytes post) ->
    fntbl_entry api memmove_body -∗
    list_slots token base (pre ++ y :: post) cap -∗
    WP list_move_call api base (length pre) nv true
      {{ _, list_slots token base (pre ++ post) cap }}.
  Proof.
    iIntros (Hn) "#Hmove Hslots". iDestruct (list_slots_fit with "Hslots") as %Hfit.
    rewrite length_app length_cons in Hfit.
    iDestruct (list_region token base pre (y :: post) cap ltac:(lia) with "Hslots")
      as (spare _) "[Hdata Hclose]".
    iEval (rewrite heap_mapsto_app) in "Hdata". iDestruct "Hdata" as "[Hmovebytes Hspare]".
    set first := base offset{void*}ₗ length pre.
    set second := base offset{void*}ₗ (Z.of_nat (length pre)+1).
    have Hy : length (val_of_loc y) = 8%nat by apply val_of_loc_n_length.
    iPoseProof (wp_memmove_bytes api first second nv true first (list_bytes post) (val_of_loc y)
      ltac:(by rewrite tail_bytes_length) ltac:(by rewrite Hy; lia) eq_refl
      ltac:(by rewrite /move_pointer Hy /second word_after) with "Hmove Hmovebytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[_ Hafter]".
    iDestruct "Hafter" as (tail Htail) "Hafter".
    iApply ("Hclose" $! post (tail ++ spare) with "[] [Hafter Hspare]").
    - iPureIntro. cbn [list_bytes]. rewrite !length_app. lia.
    - have Hsize : length (list_bytes post ++ tail) = length (list_bytes (y :: post)).
      { cbn [list_bytes]. rewrite !length_app. lia. }
      rewrite (app_assoc (list_bytes post) tail spare) (heap_mapsto_app _ (list_bytes post ++ tail)) Hsize.
      by iFrame.
  Qed.

  Definition deletion_gap base pre y post cap : iProp Σ :=
    (∃ old, ⌜length old = 8%nat⌝ ∗ (base offset{void*}ₗ length pre) ↦ old ∗
      ((base offset{void*}ₗ length pre) ↦ val_of_loc y -∗
        list_slots token base (pre ++ y :: post) cap))%I.

  (* Rollback uses the newly spare cell to move every retained item
     back one slot. The caller still needs to restore the saved value. *)
  Lemma wp_list_move_right api base pre y post cap nv :
    val_to_Z nv u64 = Some (tail_bytes post) ->
    Z.of_nat (length (pre ++ post)) < cap ->
    fntbl_entry api memmove_body -∗
    list_slots token base (pre ++ post) cap -∗
    WP list_move_call api base (length pre) nv false
      {{ _, deletion_gap base pre y post cap }}.
  Proof.
    iIntros (Hn Hfit) "#Hmove Hslots".
    iDestruct (list_region token base pre post cap ltac:(lia) with "Hslots")
      as (spare Hbytes) "[Hdata Hclose]".
    have Hroom : (8 ≤ length spare)%nat.
    { rewrite length_app in Hfit. rewrite !length_app !list_bytes_length in Hbytes. lia. }
    have Htake : length (take 8 spare) = 8%nat by rewrite length_take; lia.
    iEval (rewrite -{1}(take_drop 8 spare) app_assoc heap_mapsto_app) in "Hdata".
    iDestruct "Hdata" as "[Hmovebytes Hspare]".
    set first := base offset{void*}ₗ length pre.
    set second := base offset{void*}ₗ (Z.of_nat (length pre)+1).
    iPoseProof (wp_memmove_bytes api second first nv false first (list_bytes post) (take 8 spare)
      ltac:(by rewrite tail_bytes_length) ltac:(lia)
      ltac:(by rewrite /move_pointer Htake /second word_after) eq_refl
      with "Hmove Hmovebytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[_ Hafter]".
    iDestruct "Hafter" as (old Hlen) "Hafter".
    iEval (rewrite /move_span /= heap_mapsto_app Hlen Htake) in "Hafter".
    iDestruct "Hafter" as "[Hold Hpost]".
    iExists old. iFrame "Hold". iSplit; first by rewrite Hlen.
    iIntros "Hy".
    have Hy : length (val_of_loc y) = 8%nat by apply val_of_loc_n_length.
    iApply ("Hclose" $! (y :: post) (drop 8 spare) with "[] [Hy Hpost Hspare]").
    - iPureIntro. cbn [list_bytes]. rewrite !length_app length_drop. lia.
    - have Hsize : length (list_bytes (y :: post)) = length (list_bytes post ++ take 8 spare).
      { cbn [list_bytes]. rewrite !length_app. lia. }
      rewrite (heap_mapsto_app _ (list_bytes (y :: post))) Hsize.
      cbn [list_bytes]. rewrite (heap_mapsto_app _ (val_of_loc y)) Hy. by iFrame.
  Qed.
End Move.
