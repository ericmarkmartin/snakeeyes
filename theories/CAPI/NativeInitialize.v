From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeCells NativeBlocks
  NativeLocals NativeWrite NativeStackStorage.

(* A function with one argument and one local allocates its local
   first. After the first full write of that local the heap has a
   simpler description, as if it had been allocated with its new
   contents. No change to provenance or to the other slot is allowed. *)
Lemma overwrite_local l i old a j arg v h :
  length v = length old ->
  heap_range_free (heap_alloc l.2 old i h) a (length arg) ->
  heap_upd l v (λ _, RSt 0%nat)
    (heap_upd l old (λ _, WSt) (heap_alloc a arg j (heap_alloc l.2 old i h))) =
  heap_alloc a arg j (heap_alloc l.2 v i h).
Proof.
  intros Hlen Hfree. apply fresh_disjoint in Hfree as [_ Hdis].
  apply map_eq. intros p. unfold heap_upd, heap_alloc.
  destruct (decide (l.2 ≤ p < l.2 + length old)) as [Hp|Hp].
  - specialize (Hdis p Hp).
    have Hv : l.2 ≤ p < l.2 + length v by lia.
    rewrite (heap_update_lookup_in_range _ _ _ _ _ _ Hv)
      (heap_update_lookup_in_range _ _ _ _ _ _ Hp).
    rewrite !(heap_update_lookup_not_in_range _ _ _ _ _ _ Hdis).
    rewrite (heap_update_lookup_in_range _ _ _ _ _ _ Hp)
      (heap_update_lookup_in_range _ _ _ _ _ _ Hv). done.
  - have Hv : p < l.2 ∨ l.2 + length v ≤ p by lia.
    have Ho : p < l.2 ∨ l.2 + length old ≤ p by lia.
    rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hv)
      (heap_update_lookup_not_in_range _ _ _ _ _ _ Ho).
    destruct (decide (a ≤ p < a + length arg)) as [Ha|Ha].
    + by rewrite !(heap_update_lookup_in_range _ _ _ _ _ _ Ha).
    + have Hd : p < a ∨ a + length arg ≤ p by lia.
      rewrite !(heap_update_lookup_not_in_range _ _ _ _ _ _ Hd).
      rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hv)
        (heap_update_lookup_not_in_range _ _ _ _ _ _ Ho). done.
Qed.

Lemma allocated_pair h l a x y hs :
  alloc_new_blocks h StackAlloc [l;a] [x;y] hs ->
  stack_bytes l x 0 hs.(hs_heap) ∧ stack_bytes a y 0 hs.(hs_heap).
Proof.
  intros H. inversion H as [|? mid ? ? ? ? ? ? Hl Hrest]; subst.
  inversion Hrest as [|? endh ? ? ? ? ? ? Ha Hlast]; subst. inversion Hlast; subst.
  inversion Hl; subst. inversion Ha; subst. split.
  - by eapply bytes_preserved.
  - by eapply allocated_bytes.
Qed.

Definition local_update hs l old v :=
  {| hs_heap := heap_upd l v (λ _, RSt 0%nat)
       (heap_upd l old (λ _, WSt) hs.(hs_heap));
     hs_allocs := hs.(hs_allocs) |}.

Lemma initialize_local h l a old v arg hs :
  length v = length old ->
  alloc_new_blocks h StackAlloc [l;a] [old;arg] hs ->
  alloc_new_blocks h StackAlloc [l;a] [v;arg] (local_update hs l old v).
Proof.
  intros Hlen H. inversion H as [|? mid ? ? ? ? ? ? Hl Hrest]; subst.
  inversion Hrest as [|? endh ? ? ? ? ? ? Ha Hlast]; subst. inversion Hlast; subst.
  inversion Hl as [? ? i ? ? al1 Hloc Hnew Hin Hfree]; subst.
  inversion Ha as [? ? j ? ? al2 Kloc Knew Kin Kfree]; subst.
  cbn [hs_heap hs_allocs] in Kfree,Knew.
  unfold al1, al2 in *. unfold local_update. cbn [hs_heap hs_allocs].
  rewrite (overwrite_local _ _ _ _ _ _ _ _ Hlen Kfree) -Hlen.
  econstructor.
  - apply (AllocNewBlock _ _ i); try done; by rewrite Hlen.
  - econstructor; last constructor.
    refine (AllocNewBlock _ a j StackAlloc arg Kloc _ Kin _).
    + cbn [hs_allocs]. by rewrite Hlen.
    + cbn [hs_heap]. intros p Hp. specialize (Kfree p Hp).
      destruct (decide (l.2 ≤ p < l.2 + length old)) as [Ho|Ho].
      * unfold heap_alloc in Kfree. by rewrite heap_update_lookup_in_range // in Kfree.
      * unfold heap_alloc in *. have Hn : p < l.2 ∨ l.2 + length v ≤ p by lia.
        rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hn).
        have Hn' : p < l.2 ∨ l.2 + length old ≤ p by lia.
        by rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hn') in Kfree.
Qed.

Definition local_pair σ a l arg x hs :=
  has_layout_loc a (ot_layout PtrOp) ∧ has_layout_loc l (ot_layout PtrOp) ∧
  alloc_new_blocks σ.(st_heap) StackAlloc [l;a] [x;val_of_loc arg] hs.

Definition poison_ptr := replicate (ly_size (ot_layout PtrOp)) MPoison.

Lemma local_frame fn σ args locals arg hs :
  fn.(f_args).*2 = [void*] -> fn.(f_local_vars).*2 = [void*] ->
  frame_storage fn [val_of_loc arg] σ args locals hs ->
  ∃ a l, args = [a] ∧ locals = [l] ∧ local_pair σ a l arg poison_ptr hs.
Proof.
  intros Hargs Hlocals (Ha & Hl & mid & Hlocal & Harg).
  rewrite Hargs in Ha. rewrite Hlocals in Hl.
  have Hpoison : local_values fn = [poison_ptr].
  { unfold local_values. destruct (f_local_vars fn) as [|[s ly] [|y ys]]; try discriminate.
    injection Hlocals as ->. done. }
  rewrite Hpoison in Hlocal.
  inversion Ha as [|a ? rest ? Hla Ea]; subst. inversion Ea; subst.
  inversion Hl as [|l ? rest ? Hll El]; subst. inversion El; subst.
  exists a,l. split; first done. split; first done. split; first done. split; first done.
  inversion Hlocal as [|? h ? ? ? ? ? ? Hone Hrest]; subst.
  inversion Hrest; subst. by econstructor.
Qed.

Lemma local_written σ a l arg t hs :
  local_pair σ a l arg poison_ptr hs ->
  local_pair σ a l arg (val_of_loc t) (local_update hs l poison_ptr (val_of_loc t)).
Proof.
  intros (Ha & Hl & H). split; first done. split; first done.
  apply initialize_local; last done.
  unfold poison_ptr. rewrite length_replicate. apply val_of_loc_n_length.
Qed.

Lemma local_stacked base σ slots a l arg t hs :
  stacked base σ.(st_heap) slots ->
  local_pair σ a l arg (val_of_loc t) hs ->
  stacked base hs ((a,void*) :: (l,void*) :: slots).
Proof.
  intros Hstack (Ha & Hl & H).
  inversion H as [|? mid ? ? ? ? ? ? Hone Hrest]; subst.
  eapply (StackPush _ mid hs _ [a] [val_of_loc arg] [void*]).
  - eapply (StackPush _ _ mid slots [l] [val_of_loc t] [void*]).
    + exact Hstack.
    + by constructor.
    + constructor; [apply val_of_loc_n_length|done].
    + econstructor; [exact Hone|constructor].
  - by constructor.
  - constructor; [apply val_of_loc_n_length|done].
  - exact Hrest.
Qed.
