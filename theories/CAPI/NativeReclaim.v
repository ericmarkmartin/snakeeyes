From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeAdequacy NativeInspect NativeStackStorage
  NativeActivation NativeReply NativeFraming NativeGrowth.

(* Suspended frames and allocation-only helpers cannot change the
   bytes, lifetimes or bounds of any block already in their caller. *)
Lemma activated_extends base h next :
  heap_state_invariant base -> activation base h next -> extends_heap base h.
Proof.
  intros Hinv H. apply (pure_soundness (PROP:=iProp nativeΣ)). iApply bupd_elim.
  iMod (initialize_frozen nativeΣ {|st_heap := base; st_fntbl := ∅|} Hinv)
    as (G) "([Hheap _] & Hprev & _)".
  iMod (H _ G with "Hheap") as "[Hheap _]".
  iDestruct (observe_frozen with "Hheap Hprev") as %Hmore. done.
Qed.

Lemma growing_bounds h t l n :
  extends_heap h t -> heap_state_loc_in_bounds l n h -> heap_state_loc_in_bounds l n t.
Proof.
  intros (_ & Hsub & _) (i & al & Hl & Hi & Hb).
  exists i,al. split; first done. split; last done. by eapply lookup_weaken.
Qed.

(* A retired block is no longer alive. Its metadata still records
   the original bounds used in a comparison against NULL. *)
Lemma retiring_bounds h t k slots l n :
  free_blocks h k slots t ->
  heap_state_loc_in_bounds l n h -> heap_state_loc_in_bounds l n t.
Proof.
  induction 1 as [|h b t x ty k slots Hx _ IH]; first done.
  intros (i & al & Hl & Hi & Hb). apply IH.
  inversion Hx as [? ? j ? ? ? live dead Hj Hlookup]; subst.
  cbn [hs_allocs]. destruct (decide (i = j)) as [->|Hne].
  - rewrite Hi in Hlookup. injection Hlookup as ->.
    exists j,dead. split; first done. rewrite lookup_insert. by case_decide.
  - exists i,al. by rewrite lookup_insert_ne.
Qed.

Definition outside_slot (p : addr) (s : loc * layout) :=
  p < s.1.2 ∨ s.1.2 + s.2.(ly_size) ≤ p.

Lemma surviving_cell h t k slots p c :
  free_blocks h k slots t -> t.(hs_heap) !! p = Some c ->
  h.(hs_heap) !! p = Some c ∧ Forall (outside_slot p) slots.
Proof.
  induction 1 as [|h b t x ty k slots Hx _ IH]; first by constructor.
  intros Hc. apply IH in Hc as [Hc Hrest].
  inversion Hx; subst. cbn [hs_heap] in Hc.
  destruct (decide (x.2 ≤ p < x.2 + ly_size ty)) as [Hp|Hp].
  - by rewrite heap_free_lookup_in_range in Hc.
  - rewrite heap_free_lookup_not_in_range in Hc; last done.
    split; first done. constructor; last done. unfold outside_slot. simpl. lia.
Qed.

Lemma outside_allocations h t k ls vs lys p :
  alloc_new_blocks h k ls vs t -> Forall2 has_layout_val vs lys ->
  Forall (outside_slot p) (zip ls lys) -> t.(hs_heap) !! p = h.(hs_heap) !! p.
Proof.
  intros Ha. revert lys. induction Ha as [|h b t x v ls k vs Hx _ IH]; first done.
  intros lys Hfit Hout. inversion Hfit as [|? ly ? rest Hv Htail]; subst.
  apply Forall_cons in Hout as [Hout Hrest]. rewrite (IH rest Htail Hrest).
  inversion Hx; subst. cbn [hs_heap]. unfold heap_alloc.
  rewrite heap_update_lookup_not_in_range; first done. by rewrite Hv.
Qed.

(* A read-only stack frame can be called repeatedly in a fixed area.
   Its allocation identifiers stay retired even as addresses are reused. *)
Lemma reclaim_nested h t ls vs lys :
  heap_state_invariant h -> alloc_new_blocks h StackAlloc ls vs t ->
  Forall2 has_layout_loc ls lys -> Forall2 has_layout_val vs lys ->
  readable ls vs t ∧ extends_heap h t ∧
  ∀ u, extends_heap t u -> u.(hs_heap) = t.(hs_heap) ->
    ∃ out, free_blocks u StackAlloc (zip ls lys) out ∧
      extends_heap h out ∧ out.(hs_heap) = h.(hs_heap).
Proof.
  intros Hinv Ha Hl Hv. apply (pure_soundness (PROP:=iProp nativeΣ)). iApply bupd_elim.
  iMod (initialize_frozen nativeΣ {|st_heap := h; st_fntbl := ∅|} Hinv)
    as (G) "([Hheap _] & Hprev & _)".
  iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "Hheap") as "[Hheap Hblocks]".
  iDestruct (inspect_blocks with "Hheap Hblocks") as %Hread.
  iDestruct (observe_frozen with "Hheap Hprev") as %Hentry.
  iModIntro. rewrite bi.pure_and. iSplit; first done. rewrite bi.pure_and. iSplit; first done.
  rewrite bi.pure_forall. iIntros (u). rewrite bi.pure_impl. iIntros (Hmore).
  rewrite bi.pure_impl. iIntros (Heq). iApply bupd_elim.
  iMod (activates_growth _ _ Hmore _ G with "Hheap") as "[Hheap _]".
  iDestruct (protect_slots _ _ _ Hl Hv with "Hblocks") as "Hslots".
  iMod (heap_free_blocks_upd _ _ _ with "Hslots Hheap") as (out Hfree) "Hheap".
  iDestruct (observe_frozen with "Hheap Hprev") as %Hfinal.
  iModIntro. iPureIntro. exists out. split; first done.
  split; first done. apply (anti_symm (⊆)); last exact (proj1 Hfinal).
  rewrite map_subseteq_spec. intros p c Hc.
  destruct (surviving_cell _ _ _ _ _ _ Hfree Hc) as [Ht Hout].
  by rewrite -(outside_allocations _ _ _ _ _ _ _ Ha Hv Hout) -Heq.
Qed.

Lemma reclaim_arguments h t ls vs lys :
  heap_state_invariant h -> alloc_new_blocks h StackAlloc ls vs t ->
  Forall2 has_layout_loc ls lys -> Forall2 has_layout_val vs lys ->
  readable ls vs t ∧ ∃ out, free_blocks t StackAlloc (zip ls lys) out ∧
    extends_heap h out ∧ out.(hs_heap) = h.(hs_heap).
Proof.
  intros Hinv Ha Hl Hv.
  destruct (reclaim_nested _ _ _ _ _ Hinv Ha Hl Hv) as (Hread & [_ [_ Hvalid]] & Hclose).
  split; first done. apply Hclose; last done. by split; last split.
Qed.
