From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeCells.

Lemma free_after_alloc a v i h :
  heap_range_free h a (length v) ->
  heap_free a (length v) (heap_alloc a v i h) = h.
Proof.
  intros H. apply map_eq. intros p. unfold heap_alloc.
  destruct (decide (a ≤ p < a + length v)) as [Hp|Hp].
  - by rewrite heap_free_lookup_in_range // (H p Hp).
  - rewrite heap_free_lookup_not_in_range // heap_update_lookup_not_in_range; [done|lia].
Qed.

Lemma fresh_disjoint a v i b (w : val) h :
  heap_range_free (heap_alloc a v i h) b (length w) ->
  heap_range_free h b (length w) ∧
  ∀ p, a ≤ p < a + length v -> p < b ∨ b + length w ≤ p.
Proof.
  intros H.
  have Hdisjoint : ∀ p, b ≤ p < b + length w -> p < a ∨ a + length v ≤ p.
  { intros p Hp. specialize (H p Hp). unfold heap_alloc in H.
    destruct (decide (a ≤ p < a + length v)) as [Ha|Ha]; last lia.
    by rewrite heap_update_lookup_in_range // in H. }
  split.
  - intros p Hp. specialize (H p Hp). unfold heap_alloc in H.
    by rewrite heap_update_lookup_not_in_range // in H; apply Hdisjoint.
  - intros p Hp. destruct (decide (b ≤ p < b + length w)) as [Hb|Hb]; last lia.
    specialize (Hdisjoint p Hb). lia.
Qed.

Lemma bytes_preserved l v i b w j h :
  l.1 = ProvAlloc (Some i) ->
  heap_range_free (heap_alloc l.2 v i h) b (length w) ->
  stack_bytes l v 0 (heap_alloc b w j (heap_alloc l.2 v i h)).
Proof.
  intros Hl Hb. exists i. split; first done. intros p Hp.
  apply fresh_disjoint in Hb as [_ Hdisjoint].
  unfold heap_alloc. rewrite heap_update_lookup_not_in_range; last by apply Hdisjoint.
  by rewrite heap_update_lookup_in_range.
Qed.

Lemma free_first a v i b w j h :
  heap_range_free h a (length v) ->
  heap_range_free (heap_alloc a v i h) b (length w) ->
  heap_free a (length v) (heap_alloc b w j (heap_alloc a v i h)) = heap_alloc b w j h.
Proof.
  intros Ha Hb. apply fresh_disjoint in Hb as [Hb Hdisjoint].
  apply map_eq. intros p. unfold heap_alloc.
  destruct (decide (a ≤ p < a + length v)) as [Hp|Hp].
  - rewrite heap_free_lookup_in_range // heap_update_lookup_not_in_range.
    + by rewrite (Ha p Hp).
    + by apply Hdisjoint.
  - rewrite heap_free_lookup_not_in_range //.
    destruct (decide (b ≤ p < b + length w)) as [Hq|Hq].
    + by rewrite !heap_update_lookup_in_range.
    + rewrite !heap_update_lookup_not_in_range; [done|lia|lia|lia].
Qed.

(* Caesium frees arguments in their original order. No snapshot of
   unrelated heap cells is copied back. Dead allocation records remain
   in the provenance table and cannot be mistaken for live objects. *)
Lemma two_stack_slots h a b v w hs ly1 ly2 :
  alloc_new_blocks h StackAlloc [a;b] [v;w] hs ->
  has_layout_val v ly1 -> has_layout_val w ly2 ->
  stack_bytes b w 0 hs.(hs_heap) ∧
  ∃ ht, free_blocks hs StackAlloc [(a,ly1);(b,ly2)] ht ∧ ht.(hs_heap) = h.(hs_heap).
Proof.
  intros H Hv Hw. unfold has_layout_val in Hv, Hw.
  inversion H as [|? m ? ? ? ? ? ? Ha Hrest]; subst.
  inversion Hrest as [|? u ? ? ? ? ? ? Hb Hend]; subst.
  inversion Hend; subst.
  inversion Ha as [? ? i ? ? al1 Hloc Hnew Hin Hfree]; subst.
  inversion Hb as [? ? j ? ? al2 Kloc Knew Kin Kfree]; subst.
  cbn [hs_heap hs_allocs] in Knew, Kfree.
  clear H Hrest Hend Ha Hb. have Hne : i ≠ j.
  { intros Hij. rewrite -Hij lookup_insert in Knew. by case_decide. }
  split; first by apply allocated_bytes.
  eexists. split.
  - econstructor.
    + eapply (FreeBlock _ _ i _ _ v); [done| |done|].
      * cbn [hs_allocs]. rewrite lookup_insert_ne // lookup_insert. rewrite -Hv. by case_decide.
      * eapply bytes_lookup; first by eapply bytes_preserved. done.
    + econstructor; last constructor.
      eapply (FreeBlock _ _ j _ _ w); [done| |done|].
      * cbn [hs_allocs]. rewrite lookup_insert_ne // lookup_insert. rewrite -Hw. by case_decide.
      * cbn [hs_heap]. rewrite -Hv (free_first _ _ _ _ _ _ _ Hfree Kfree).
        eapply bytes_lookup; first by apply allocated_bytes. done.
  - cbn [hs_heap]. rewrite -Hv -Hw (free_first _ _ _ _ _ _ _ Hfree Kfree).
    apply free_after_alloc. by apply fresh_disjoint in Kfree as [? _].
Qed.
