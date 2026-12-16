From caesium Require Import notation.
From SnakeEyes.Palladium Require Import ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeStart NativeRead
  NativeCells NativeBlocks NativeReturn NativeSpace NativeHistory.

From SnakeEyes.Examples.CFunctions Require Import HelperSlots.

(* A unary object getter needs one ordinary pointer argument slot.
   Its address and provenance are chosen by the execution relation. *)
Definition unary_layout (fn : function) := fn.(f_args).*2 = [void*].
Definition unary_slot fn receiver σ a hs := arguments fn [val_of_loc receiver] σ [a] hs.
Definition unary_frame fn a := entered_frame fn [a].
Definition unary_change fn receiver σ τ :=
  ∃ a hs, unary_slot fn receiver σ a hs ∧ released (unary_frame fn a) (entry_state σ hs) τ.

Lemma unary_reserve fn receiver σ i a :
  unary_layout fn -> room σ i a -> ∃ hs, unary_slot fn receiver σ (slot i a) hs.
Proof.
  intros Hframe (Hi & Ha & Hr & Hfree).
  have Hlen : length (val_of_loc receiver) = ly_size (ot_layout PtrOp)
    by apply val_of_loc_n_length.
  eexists. split.
  - unfold unary_layout in Hframe. rewrite Hframe. by repeat constructor.
  - econstructor; last constructor.
    eapply (AllocNewBlock _ _ i); [done|done| |]; cbn [slot fst snd]; by rewrite Hlen.
Qed.

Lemma one_stack_slot h a v hs ly :
  alloc_new_blocks h StackAlloc [a] [v] hs ->
  has_layout_val v ly -> stack_bytes a v 0 hs.(hs_heap) ∧
  ∃ ht, free_blocks hs StackAlloc [(a,ly)] ht ∧ ht.(hs_heap) = h.(hs_heap).
Proof.
  intros Ha Hlen. unfold has_layout_val in Hlen.
  inversion Ha as [|? m ? ? ? ? ? ? Hslot Hrest]; subst.
  inversion Hrest; subst. inversion Hslot as [? ? i ? ? entry Hloc Hnew Hin Hfree]; subst.
  split; first by apply allocated_bytes.
  eexists. split.
  - econstructor; last constructor.
    eapply (FreeBlock _ _ i _ _ v); [done| |done|].
    + cbn [hs_allocs]. rewrite lookup_insert -Hlen. by case_decide.
    + eapply bytes_lookup; first by apply allocated_bytes. done.
  - cbn [hs_heap]. rewrite -Hlen. by apply free_after_alloc.
Qed.

Lemma unary_access fn receiver σ a hs :
  unary_layout fn -> unary_slot fn receiver σ a hs ->
  has_layout_loc a (ot_layout PtrOp) ∧ stack_bytes a (val_of_loc receiver) 0 hs.(hs_heap) ∧
  ∃ τ, released (unary_frame fn a) (entry_state σ hs) τ ∧
    τ.(st_heap).(hs_heap) = σ.(st_heap).(hs_heap).
Proof.
  intros Hlayout [Hl Ha]. unfold unary_layout in Hlayout. rewrite Hlayout in Hl.
  split; first by inversion Hl.
  destruct (one_stack_slot _ _ _ _ (ot_layout PtrOp) Ha (val_of_loc_n_length _ _))
    as [Hb (ht & Hfree & Hbytes)].
  split; first done. exists (entry_state σ ht). split; last done.
  unfold released, unary_frame, entered_frame. cbn [rf_locs]. by rewrite Hlayout.
Qed.

Lemma unary_preserved fn receiver σ τ :
  unary_layout fn -> unary_change fn receiver σ τ -> preserved σ τ.
Proof.
  intros Hframe (a & hs & Hin & [Hfree Ht]).
  destruct (unary_access fn receiver σ a hs Hframe Hin) as
    (_ & _ & t & [Hf _] & Hrestore).
  have Heq := free_blocks_inj _ _ _ _ _ Hfree Hf.
  split; first done. split; first by rewrite Heq. split.
  - destruct (stack_fresh _ _ _ _ (proj2 Hin)) as [Hkeep Hfresh].
    eapply stack_keeps; [exact Hfree|exact Hkeep|].
    unfold unary_frame, entered_frame. cbn [rf_locs].
    unfold unary_layout in Hframe. rewrite Hframe. inversion Hfresh. by repeat constructor.
  - intros Hσ. eapply free_blocks_invariant; first exact Hfree.
    eapply alloc_new_blocks_invariant; [exact (proj2 Hin)|done].
Qed.

Lemma unary_arguments fn receiver σ ls hs :
  unary_layout fn -> arguments fn [val_of_loc receiver] σ ls hs ->
  ∃ a, ls = [a].
Proof.
  intros Hlayout [Hl _]. have Heq := Forall2_length _ _ _ Hl.
  unfold unary_layout in Hlayout. rewrite Hlayout in Heq.
  destruct ls as [|a [|b ls]]; try discriminate. by exists a.
Qed.

Lemma unary_change_exact fn receiver σ τ :
  unary_layout fn ->
  helper_change fn [val_of_loc receiver] σ τ <-> unary_change fn receiver σ τ.
Proof.
  intros Hl. split.
  - intros (ls & hs & H & Hfree). destruct (unary_arguments _ _ _ _ _ Hl H) as (a & ->).
    by exists a,hs.
  - intros (a & hs & H & Hfree). by exists [a],hs.
Qed.
