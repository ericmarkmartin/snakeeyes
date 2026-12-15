From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Memory PointerArray.
From SnakeEyes.CPython Require Import MemoryGC.

Local Open Scope Z_scope.

(* The initialized prefix records actual Caesium pointer bytes, including
   provenance. All capacity beyond it is arbitrary writable storage. *)
Fixpoint list_bytes (xs : list loc) : val :=
  match xs with
  | [] => []
  | x :: tail => (val_of_loc x ++ list_bytes tail)%list
  end.

Lemma list_bytes_length xs : length (list_bytes xs) = (8 * length xs)%nat.
Proof.
  induction xs as [|x xs IH]; first done.
  cbn [list_bytes]. rewrite length_app length_cons IH.
  have Hx : length (val_of_loc x) = 8%nat by apply val_of_loc_n_length. lia.
Qed.

Lemma list_bytes_append xs q :
  list_bytes (xs ++ [q]) = (list_bytes xs ++ val_of_loc q)%list.
Proof.
  induction xs as [|x xs IH]; cbn [app list_bytes]; first by rewrite app_nil_r.
  by rewrite IH app_assoc.
Qed.

Definition list_contents (xs : list loc) (cap : Z) (old : option val) :=
  Z.of_nat (length xs) ≤ cap /\
  match old with
  | None => xs = [] /\ cap = 0
  | Some data => Z.of_nat (length data) = cap * 8 /\
      ∃ tail, data = (list_bytes xs ++ tail)%list
  end.

Lemma larger_list_contents xs n old m data :
  list_contents xs n old -> n < m ->
  resized (max_int i64) old (m*8) data ->
  list_contents xs m (Some data).
Proof.
  intros [Hlen Hbefore] Hm Hafter. split; first lia.
  split; first exact (proj1 (proj2 Hafter)). destruct old as [before|].
  - destruct Hbefore as [Hbytes [tail Heq]].
    destruct (resized_larger _ _ _ _ Hafter ltac:(lia)) as [extra [-> _]].
    exists (tail ++ extra)%list. by rewrite Heq app_assoc.
  - destruct Hbefore as [-> _]. by exists data.
Qed.

Section ListSlots.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition list_slots base xs cap : iProp Σ :=
    (∃ old, ⌜list_contents xs cap old⌝ ∗
      input_block NULL_loc (owned_block (aligned_ticket token)) MemDomain base old)%I.

  Lemma list_slots_fit base xs cap :
    list_slots base xs cap -∗ ⌜Z.of_nat (length xs) ≤ cap⌝.
  Proof. iDestruct 1 as (old [Hlen _]) "_". done. Qed.

  Lemma list_slots_empty : ⊢ list_slots NULL_loc [] 0.
  Proof. by iExists None. Qed.

  Lemma list_slots_next base xs cap q :
    Z.of_nat (length xs) < cap ->
    list_slots base xs cap -∗
    (base offset{void*}ₗ length xs) ↦|void*| ∗
    ((base offset{void*}ₗ length xs) ↦ val_of_loc q -∗ list_slots base (xs ++ [q]) cap).
  Proof.
    iIntros (Hroom) "Hslots". iDestruct "Hslots" as (old [_ Hdata]) "Hblock".
    destruct old as [data|]; last by destruct Hdata; lia.
    destruct Hdata as [Hlength [tail ->]].
    iDestruct "Hblock" as "([%Hbase Hticket] & Hdata)".
    have Hlen : (8 ≤ length tail)%nat.
    { rewrite length_app list_bytes_length in Hlength. lia. }
    have Hslot : (base +ₗ length (list_bytes xs)) = base offset{void*}ₗ length xs.
    { rewrite list_bytes_length /offset_loc Nat2Z.inj_mul. done. }
    have Htake : length (take 8 tail) = 8%nat by rewrite length_take; lia.
    have Hq : length (val_of_loc q) = 8%nat by apply val_of_loc_n_length.
    iEval (rewrite heap_mapsto_app Hslot) in "Hdata". iDestruct "Hdata" as "[Hprefix Htail]".
    iAssert ((base offset{void*}ₗ length xs) ↦ (take 8 tail ++ drop 8 tail))%I
      with "[Htail]" as "Htail"; first by rewrite take_drop.
    iEval (rewrite heap_mapsto_app Htake) in "Htail".
    iDestruct "Htail" as "[Hslot Hrest]". iSplitL "Hslot".
    - iExists (take 8 tail). iFrame. iSplit; first done.
      iPureIntro. by apply has_layout_loc_offset_loc; first exists 1.
    - iIntros "Hq". set data := (list_bytes xs ++ val_of_loc q ++ drop 8 tail)%list.
      have Hsame : length data = length (list_bytes xs ++ tail).
      { rewrite /data !length_app Hq length_drop. lia. }
      iExists (Some data). iSplit.
      { iPureIntro. split; first by rewrite length_app /=; lia.
        split; first by rewrite Hsame. exists (drop 8 tail). by rewrite list_bytes_append -app_assoc. }
      rewrite /= /owned_block /aligned_ticket Hsame. iFrame "Hticket". iSplit; first done.
      rewrite /data heap_mapsto_app Hslot heap_mapsto_app Hq. by iFrame.
  Qed.
End ListSlots.
