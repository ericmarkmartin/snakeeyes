From caesium Require Import notation.

(* Byte ownership and read locks for a private automatic variable.
   The surrounding heap can contain any other allocations. *)
Definition cell_bytes (a : addr) (aid : alloc_id) (n : nat) (v : val) (h : heap) :=
  ∀ p, a ≤ p < a + length v ->
    h !! p = Some (HeapCell aid (RSt n) (default MPoison (v !! Z.to_nat (p-a)))).

Definition stack_bytes (l : loc) (v : val) (n : nat) (h : heap) :=
  ∃ aid, l.1 = ProvAlloc (Some aid) ∧ cell_bytes l.2 aid n v h.

Lemma cells_lookup_locked a aid lk v h P Q :
  (∀ p, a ≤ p < a + length v ->
    h !! p = Some (HeapCell aid lk (default MPoison (v !! Z.to_nat (p-a))))) ->
  P aid -> Q lk -> heap_lookup a v P Q h.
Proof.
  revert a. induction v as [|b vs IH]; first done.
  intros a H HP HQ. split.
  - exists aid,lk. split; last done.
    specialize (H a ltac:(simpl; lia)). by rewrite Z.sub_diag in H.
  - apply IH; [|done|done]. intros p Hp. rewrite H; last (simpl; lia).
    replace (Z.to_nat (p - a)) with (S (Z.to_nat (p - Z.succ a))) by lia. done.
Qed.

Lemma cells_lookup a aid n v h P Q :
  cell_bytes a aid n v h -> P aid -> Q (RSt n) ->
  heap_lookup a v P Q h.
Proof. apply cells_lookup_locked. Qed.

Lemma bytes_lookup l v n h P :
  stack_bytes l v n h -> P (RSt n) -> heap_lookup_loc l v P h.
Proof.
  intros (aid & Hloc & H) HP. eapply cells_lookup; eauto.
Qed.

Lemma allocated_bytes l v aid h :
  l.1 = ProvAlloc (Some aid) ->
  stack_bytes l v 0 (heap_alloc l.2 v aid h).
Proof.
  intros H. exists aid. split; first done. intros p Hp.
  unfold heap_alloc. by rewrite heap_update_lookup_in_range.
Qed.

Definition take_read (st : option lock_state) :=
  match st with Some (RSt n) => RSt (S n) | _ => WSt end.
Definition drop_read (st : option lock_state) :=
  match st with Some (RSt (S n)) => RSt n | _ => WSt end.

Lemma bytes_read l v n h :
  stack_bytes l v n h ->
  stack_bytes l v (S n) (heap_upd l v take_read h).
Proof.
  intros (aid & Hloc & H). exists aid. split; first done. intros p Hp.
  unfold heap_upd. rewrite heap_update_lookup_in_range // (H p Hp). done.
Qed.

Lemma bytes_restore l v n h :
  stack_bytes l v n h ->
  heap_upd l v drop_read (heap_upd l v take_read h) = h.
Proof.
  intros (aid & Hloc & H). apply map_eq. intros p.
  destruct (decide (l.2 ≤ p < l.2 + length v)) as [Hp|Hp]; unfold heap_upd.
  - rewrite !heap_update_lookup_in_range // (H p Hp). done.
  - rewrite !heap_update_lookup_not_in_range; [done|lia|lia].
Qed.
