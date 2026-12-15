From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory SequenceCopies.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize Memory.
From SnakeEyes.CPython Require Import ReserveCells MemoryGC MemCopyModel RepeatHelpersCode
  RepeatMemoryStep RepeatMemory ListSlots ListRegion.

Local Open Scope Z_scope.

Lemma list_bytes_copies xs k :
  list_bytes (copies k xs) = copies k (list_bytes xs).
Proof.
  induction k; first done.
  cbn [copies]. by rewrite list_bytes_app IHk.
Qed.

Section Copy.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma list_capacity_bound base xs cap :
    signed_blocks token -> list_slots token base xs cap -∗ ⌜cap * 8 ≤ max_int i64⌝.
  Proof.
    iIntros (Hlimit) "Hslots". iDestruct "Hslots" as (data [_ Hdata]) "Hblock".
    destruct data as [bytes|]; last by destruct Hdata as [_ ->].
    destruct Hdata as [Hsize _]. iDestruct "Hblock" as "([_ Hticket] & _)".
    iDestruct (Hlimit with "Hticket") as %Hlimit'. iPureIntro. lia.
  Qed.

  (* The initialized segment is copied in units of raw bytes. Rebuild
     the array, preserving each pointer value and the unused tail. *)
  Lemma wp_repeat_slots api copy base dv sv (xs : list loc) cap n :
    0 < Z.of_nat (length xs) -> 1 < n -> Z.of_nat (length xs) * n ≤ cap ->
    val_to_Z dv i64 = Some (8 * (Z.of_nat (length xs) * n)) ->
    val_to_Z sv i64 = Some (8 * Z.of_nat (length xs)) ->
    fntbl_entry api (impl__Py_memory_repeat copy) -∗ fntbl_entry copy memcpy_body -∗
    list_slots token base xs cap -∗
    WP Call (Val api) [Val base; Val dv; Val sv]
      {{ _, list_slots token base (repeat_items n xs) cap }}.
  Proof.
    iIntros (Hxs Hn Hcap Hd Hs) "Hapi Hcopy Hslots".
    iDestruct (list_region token base [] xs cap ltac:(nia) with "Hslots")
      as (tail Hsize) "[Hdata Hclose]".
    cbn [app list_bytes] in Hsize.
    iEval (rewrite /= offset_loc_0) in "Hdata Hclose".
    set k := Z.to_nat n. set bytes := list_bytes xs.
    have Hk : Z.of_nat k = n by unfold k; lia.
    have Hbytes : (0 < length bytes)%nat by rewrite /bytes list_bytes_length; lia.
    have Hsrc : Z.of_nat (length bytes) = 8 * Z.of_nat (length xs)
      by rewrite /bytes list_bytes_length Nat2Z.inj_mul.
    have Htotal : Z.of_nat (length (copies k bytes)) = 8 * (Z.of_nat (length xs) * n).
    { rewrite copies_length Nat2Z.inj_mul Hk Hsrc. ring. }
    set extra := length (copies (k-1) bytes).
    have Hlen : length (copies k bytes) = (length bytes + extra)%nat.
    { rewrite /extra !copies_length. nia. }
    have Htake : length (take extra tail) = extra.
    { rewrite length_take. rewrite length_app in Hsize. fold bytes in Hsize. nia. }
    have Hsame : length (copies k bytes) = length (bytes ++ take extra tail)
      by rewrite length_app Htake.
    rewrite -Htotal in Hd. rewrite -Hsrc in Hs.
    iEval (rewrite -{1}(take_drop extra tail) app_assoc heap_mapsto_app -Hsame) in "Hdata".
    iDestruct "Hdata" as "[Hprefix Hrest]".
    iPoseProof (wp_memory_repeat api copy base dv sv bytes (take extra tail) k
      ltac:(lia) Hbytes Htake Hd Hs with "Hapi Hcopy Hprefix") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[_ Hprefix]".
    iApply ("Hclose" $! (repeat_items n xs) (drop extra tail) with "[] [Hprefix Hrest]").
    - iPureIntro. rewrite /repeat_items list_bytes_copies !length_app length_drop.
      fold k bytes. rewrite Hlen. rewrite length_take in Htake. lia.
    - rewrite /repeat_items list_bytes_copies heap_mapsto_app. by iFrame.
  Qed.
End Copy.
