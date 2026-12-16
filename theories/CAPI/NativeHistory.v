From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeReturn.

(* Returning from a nested method can add dead stack allocations.
   Requiring the entire heap_state to be equal would exclude that
   behavior. Keep the original allocation records and all heap bytes. *)
Definition keeps (before after : allocs) :=
  ∀ i a, before !! i = Some a -> after !! i = Some a.

Definition preserved (σ τ : state) :=
  τ.(st_fntbl) = σ.(st_fntbl) ∧
  τ.(st_heap).(hs_heap) = σ.(st_heap).(hs_heap) ∧
  keeps σ.(st_heap).(hs_allocs) τ.(st_heap).(hs_allocs) ∧
  (heap_state_invariant σ.(st_heap) -> heap_state_invariant τ.(st_heap)).

Lemma preserved_refl σ : preserved σ σ.
Proof. unfold preserved, keeps. naive_solver. Qed.

Lemma preserved_trans σ τ υ :
  preserved σ τ -> preserved τ υ -> preserved σ υ.
Proof.
  intros [Hf [Hb [Hm Hi]]] [Gf [Gb [Gm Gi]]].
  split; first congruence. split; first congruence.
  split; last by auto. intros i a Ha. by apply Gm, Hm.
Qed.

Lemma keeps_insert m n i a :
  keeps m n -> keeps (<[i:=a]>m) (<[i:=a]>n).
Proof.
  intros H j b. destruct (decide (i = j)) as [->|Hne].
  - rewrite !lookup_insert. by case_decide.
  - rewrite !lookup_insert_ne //. apply H.
Qed.

Lemma new_record m i a :
  m !! i = None -> keeps m (<[i:=a]> m).
Proof.
  intros Hi j b Hj. have Hne : i ≠ j by congruence. by rewrite lookup_insert_ne.
Qed.

Definition fresh_slot (m : allocs) (l : loc) :=
  ∀ i, l.1 = ProvAlloc (Some i) -> m !! i = None.

Lemma stack_fresh h hs ls vs :
  alloc_new_blocks h StackAlloc ls vs hs ->
  keeps h.(hs_allocs) hs.(hs_allocs) ∧ Forall (fresh_slot h.(hs_allocs)) ls.
Proof.
  induction 1 as [h|h t hs l v ls k vs Hslot Hrest [Hkeep Hfresh]].
  - split; [by intros i a|constructor].
  - inversion Hslot as [? ? i ? ? a Hloc Hnew]; subst.
    have Hprev := new_record _ _ a Hnew. cbn [hs_allocs] in Hkeep,Hfresh.
    split; first by intros j b Hb; apply Hkeep,Hprev.
    constructor.
    + intros j Heq. rewrite Hloc in Heq. by injection Heq as <-.
    + apply Forall_forall. intros b Hb j Hj.
      rewrite Forall_forall in Hfresh. specialize (Hfresh _ Hb j Hj).
      destruct (hs_allocs h !! j) eqn:He; last done.
      apply Hprev in He. congruence.
Qed.

Lemma stack_keeps m h ht slots :
  free_blocks h StackAlloc slots ht ->
  keeps m h.(hs_allocs) ->
  Forall (λ p, fresh_slot m p.1) slots ->
  keeps m ht.(hs_allocs).
Proof.
  induction 1 as [h|h t ht l ly k slots Hslot Hrest IH]; first done.
  intros Hkeep Hfresh. inversion Hfresh as [|? ? Hhead Htail]; subst.
  apply IH; last done. inversion Hslot as [? ? i ? ? ? a d Hloc]; subst.
  intros j b Hj. have Hne : i ≠ j.
  { intros E. subst j. specialize (Hhead i Hloc). congruence. }
  cbn [hs_allocs]. rewrite lookup_insert_ne //. by apply Hkeep.
Qed.

Lemma pair_keeps fn self obj σ a b hs τ :
  pair_layout fn -> pair_storage fn self obj σ a b hs ->
  released (pair_frame fn a b) (entry_state σ hs) τ ->
  keeps σ.(st_heap).(hs_allocs) τ.(st_heap).(hs_allocs).
Proof.
  intros Hlayout [_ Ha] [Hfree _].
  destruct (stack_fresh _ _ _ _ Ha) as [Hkeep Hfresh].
  eapply stack_keeps; [exact Hfree|exact Hkeep|].
  unfold pair_layout in Hlayout. unfold pair_frame, entered_frame.
  cbn [rf_locs]. rewrite Hlayout. inversion Hfresh as [|? ? H1 H2]; subst.
  inversion H2; subst. by repeat constructor.
Qed.
