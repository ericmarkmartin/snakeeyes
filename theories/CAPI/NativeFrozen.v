From iris.algebra Require Import auth gmap.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeCells NativeFraming.

(* Removing a range from the fragment leaves all allocation metadata
   available for further loans, including loans from the same block. *)
Fixpoint cut_bytes (p : addr) (n : nat) (h : heap) : heap :=
  match n with
  | O => h
  | S k => cut_bytes (p+1) k (delete p h)
  end.

Definition cut_frozen (h : heap_state) (l : loc) (v : val) :=
  {| hs_heap := cut_bytes l.2 (length v) h.(hs_heap);
     hs_allocs := h.(hs_allocs) |}.

Lemma cut_bytes_outside h p (n : nat) a :
  a < p ∨ p + n ≤ a -> cut_bytes p n h !! a = h !! a.
Proof.
  revert h p. induction n as [|n IH]; intros h p H; first done.
  cbn [cut_bytes]. rewrite IH; last lia. by rewrite lookup_delete_ne; last lia.
Qed.

Lemma cut_frozen_preserves h (l : loc) (v : val) (l' : loc) (v' : val) :
  l.2 + length v ≤ l'.2 ∨ l'.2 + length v' ≤ l.2 ->
  stack_bytes l' v' 0 h.(hs_heap) ->
  stack_bytes l' v' 0 (cut_frozen h l v).(hs_heap).
Proof.
  intros Hdis (i & Hi & Hb). exists i. split; first done.
  intros a Ha. cbn [cut_frozen hs_heap]. rewrite cut_bytes_outside; [by apply Hb|lia].
Qed.

(* A proved in-bounds interval in the framed heap can be lent to a
   concrete callee. The caller retains the rest of the map and all
   allocation records, including those of retired blocks. *)
Section Frozen.
  Context `{!heapG Σ}.

  Local Notation cells h := (own heap_heap_name (◯ to_heapUR h)).

  Lemma frozen_byte (h : heap) (l : loc) i b :
    l.1 = ProvAlloc (Some i) ->
    h !! l.2 = Some (HeapCell i (RSt 0) b) ->
    cells h ⊣⊢ heap_mapsto_mbyte l 1 b ∗ cells (delete l.2 h).
  Proof.
    intros Hi Hlookup.
    have Hcut : to_heapUR h =
      {[l.2 := to_heap_cellR (HeapCell i (RSt 0) b)]} ⋅ to_heapUR (delete l.2 h).
    { rewrite -insert_singleton_op; last by apply lookup_to_heapUR_None, lookup_delete_eq.
      rewrite -to_heapUR_insert insert_delete (insert_id _ _ _ Hlookup). by case_decide. }
    rewrite Hcut auth_frag_op own_op heap_mapsto_mbyte_eq /heap_mapsto_mbyte_def.
    iSplit.
    - iIntros "[Hb $]". iExists i. by iFrame.
    - iIntros "[Hb $]". iDestruct "Hb" as (j Hj) "Hb". by have -> : i = j by congruence.
  Qed.

  Lemma frozen_range l v h :
    stack_bytes l v 0 h ->
    loc_in_bounds l (length v) -∗ cells h -∗
      l ↦ v ∗ cells (cut_bytes l.2 (length v) h) ∗
      (l ↦ v -∗ cells (cut_bytes l.2 (length v) h) -∗ cells h).
  Proof.
    revert l h. induction v as [|b v IH]; intros l h Hbytes.
    - rewrite heap_mapsto_nil. cbn [length cut_bytes]. iIntros "$ $". by iIntros "_ $".
    - destruct Hbytes as (i & Hi & Hread).
      have Hhead : h !! l.2 = Some (HeapCell i (RSt 0) b).
      { specialize (Hread l.2 ltac:(simpl; lia)). by rewrite Z.sub_diag in Hread. }
      have Htail : stack_bytes (l +ₗ 1) v 0 (delete l.2 h).
      { exists i. split; first done. intros p Hp.
        change (l.2 + 1 ≤ p < l.2 + 1 + length v) in Hp.
        rewrite lookup_delete_ne; last lia. rewrite Hread; last (simpl; lia).
        replace (Z.to_nat (p - l.2)) with (S (Z.to_nat (p - (l.2 + 1)))) by lia. done. }
      rewrite heap_mapsto_cons_mbyte (frozen_byte _ _ _ _ Hi Hhead).
      replace (length (b::v)) with (1 + length v)%nat by done.
      rewrite -loc_in_bounds_split.
      iIntros "[#Hb #Ht] [Hbyte Hrest]".
      iDestruct (IH _ _ Htail with "Ht Hrest") as "(Hv & $ & Hclose)".
      iSplitL "Hbyte Hv"; first by iFrame.
      iIntros "(Hbyte & _ & Hv) Htail". iFrame "Hbyte". by iApply ("Hclose" with "Hv Htail").
  Qed.

  Lemma frozen_bound h l n :
    heap_state_loc_in_bounds l n h ->
    frozen_cells h -∗ loc_in_bounds l n.
  Proof.
    iIntros ((i & al & Hi & Ha & Hr & Hlo & Hhi)) "(_ & #Hmeta & _)".
    rewrite loc_in_bounds_eq. destruct Hr. iExists i,al. repeat iSplit; try done.
    rewrite alloc_meta_eq. iApply (big_sepM_lookup _ _ i with "Hmeta").
    by rewrite /to_alloc_meta_map lookup_fmap Ha.
  Qed.

  Lemma frozen_take h l v :
    heap_state_loc_in_bounds l (length v) h ->
    stack_bytes l v 0 h.(hs_heap) ->
    frozen_cells h -∗ l ↦ v ∗ frozen_cells (cut_frozen h l v) ∗
      (l ↦ v -∗ frozen_cells (cut_frozen h l v) -∗ frozen_cells h).
  Proof.
    iIntros (Hbounds Hbytes) "H".
    iDestruct (frozen_bound _ _ _ Hbounds with "H") as "#Hb".
    iDestruct "H" as "(Hmap & #Hmeta & Halive)".
    iDestruct (frozen_range _ _ _ Hbytes with "Hb Hmap") as "($ & Htail & Hclose)".
    iSplitL "Htail Halive"; first by iFrame "Htail Hmeta Halive".
    iIntros "Hl (Htail & _ & Halive)". iFrame "Hmeta Halive". by iApply ("Hclose" with "Hl").
  Qed.

  Theorem frozen_loan h l v :
    heap_state_loc_in_bounds l (length v) h ->
    stack_bytes l v 0 h.(hs_heap) ->
    frozen_cells h -∗ l ↦ v ∗ (l ↦ v -∗ frozen_cells h).
  Proof.
    iIntros (Hbounds Hbytes) "H".
    iDestruct (frozen_take _ _ _ Hbounds Hbytes with "H") as "($ & Htail & Hclose)".
    iIntros "Hl". by iApply ("Hclose" with "Hl").
  Qed.
End Frozen.
