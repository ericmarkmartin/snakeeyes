From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListSetWrite.

Local Open Scope Z_scope.

Section Encoding.
  Context {O : Type}.
  Variable ptr : O -> loc.

  (* calloc supplies eight zero bytes for a hole. A live item instead
     carries pointer fragments identifying its allocation. *)
  Definition slot_value (item : option O) : val :=
    match item with Some y => val_of_loc (ptr y) | None => NULL_bytes end.

  Fixpoint builder_bytes (slots : list (option O)) : val :=
    match slots with
    | [] => []
    | item :: rest => (slot_value item ++ builder_bytes rest)%list
    end.

  Lemma slot_pointer item :
    val_to_loc (slot_value item) = Some (default NULL_loc (ptr <$> item)).
  Proof.
    destruct item as [x|]; first apply val_to_of_loc.
    rewrite /slot_value /val_to_loc /val_to_loc_n /NULL_bytes. simpl. by rewrite bool_decide_true.
  Qed.

  Lemma slot_length item : length (slot_value item) = 8%nat.
  Proof. destruct item; last done. apply val_of_loc_n_length. Qed.

  Lemma builder_bytes_length slots : length (builder_bytes slots) = (8 * length slots)%nat.
  Proof.
    induction slots as [|x slots IH]; first done.
    cbn [builder_bytes]. rewrite length_app length_cons slot_length IH. lia.
  Qed.

  Lemma builder_bytes_app slots rest :
    builder_bytes (slots ++ rest) = (builder_bytes slots ++ builder_bytes rest)%list.
  Proof.
    induction slots as [|x slots IH]; first done.
    cbn [app builder_bytes]. by rewrite IH app_assoc.
  Qed.

  Lemma builder_bytes_full xs : builder_bytes (Some <$> xs) = list_bytes (ptr <$> xs).
  Proof. induction xs; first done. by rewrite !fmap_cons /= IHxs. Qed.

  Lemma builder_bytes_vacant n :
    0 ≤ n -> builder_bytes (vacant n) = repeat zero_byte (Z.to_nat (n * 8)).
  Proof.
    intros Hn. rewrite /vacant Z2Nat.inj_mul; try lia.
    generalize (Z.to_nat n). intros k. induction k as [|k IH]; first done.
    rewrite Nat.mul_succ_l Nat.add_comm repeat_app.
    cbn [repeat builder_bytes]. by rewrite IH.
  Qed.
End Encoding.

Section Storage.
  Context `{!refinedcG Σ}.
  Context {O : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ptr : O -> loc.

  Definition builder_slots base slots : iProp Σ :=
    (if decide (length slots = 0%nat) then ⌜base = NULL_loc⌝
     else owned_block (aligned_ticket token) MemDomain base (builder_bytes ptr slots))%I.

  Lemma builder_slots_empty : ⊢ builder_slots NULL_loc [].
  Proof. unfold builder_slots. case_decide; last done. iPureIntro. done. Qed.

  Lemma builder_slots_full base xs :
    builder_slots base (Some <$> xs) -∗ list_slots token base (ptr <$> xs) (length xs).
  Proof.
    rewrite /builder_slots builder_bytes_full. iIntros "Hslots".
    destruct (decide (length (Some <$> xs) = 0%nat)) as [Hempty|Hfilled].
    - rewrite length_fmap in Hempty. apply nil_length_inv in Hempty. subst xs. iDestruct "Hslots" as %->.
      by iApply list_slots_empty.
    - iExists (Some (list_bytes (ptr <$> xs))). iFrame. iPureIntro.
      rewrite /list_contents list_bytes_length !length_fmap.
      split; first lia. split; first lia. exists []. by rewrite app_nil_r.
  Qed.

  Lemma builder_slots_replace base slots i old y :
    at_index slots i = Some old -> builder_slots base slots -∗
    ⌜has_layout_loc (base offset{void*}ₗ i) void*⌝ ∗
    (base offset{void*}ₗ i) ↦ slot_value ptr old ∗
    ((base offset{void*}ₗ i) ↦ val_of_loc (ptr y) -∗
      builder_slots base (replace_at slots i (Some y))).
  Proof.
    iIntros (Hhit) "Hs".
    have Hlen := replace_at_length _ _ (Some y) _ Hhit.
    have Hlookup := at_index_lookup _ _ _ Hhit.
    have Hi : 0 ≤ i by rewrite /at_index in Hhit;
      destruct (i <? 0) eqn:Hi; [discriminate|by apply Z.ltb_ge].
    have Hlt := lookup_lt_Some _ _ _ Hlookup.
    rewrite /builder_slots Hlen !decide_False; try lia.
    iDestruct "Hs" as "([%Hal Htoken] & Hdata)".
    set pre := take (Z.to_nat i) slots.
    set rest := drop (S (Z.to_nat i)) slots.
    have Hbytes : builder_bytes ptr slots =
        (builder_bytes ptr pre ++ slot_value ptr old ++ builder_bytes ptr rest)%list.
    { rewrite /pre /rest -{1}(take_drop_middle _ _ _ Hlookup) builder_bytes_app. done. }
    have Hoff : base +ₗ length (builder_bytes ptr pre) = base offset{void*}ₗ i.
    { rewrite builder_bytes_length /pre length_take Nat.min_l; last lia.
      by rewrite /offset_loc Nat2Z.inj_mul (Z2Nat.id i Hi). }
    iEval (rewrite Hbytes heap_mapsto_app Hoff heap_mapsto_app) in "Hdata".
    iDestruct "Hdata" as "(Hpre & Hold & Hrest)".
    iFrame "Hold". iSplit.
    { iPureIntro. by apply has_layout_loc_offset_loc; first exists 1. }
    iIntros "Hnew". rewrite /owned_block !builder_bytes_length Hlen.
    iSplitL "Htoken"; first by iFrame.
    rewrite /replace_at builder_bytes_app. cbn [builder_bytes].
    rewrite heap_mapsto_app Hoff heap_mapsto_app.
    have Hq : length (val_of_loc (ptr y)) = 8%nat by apply val_of_loc_n_length.
    rewrite Hq. iEval (rewrite slot_length) in "Hrest". by iFrame.
  Qed.
End Storage.
