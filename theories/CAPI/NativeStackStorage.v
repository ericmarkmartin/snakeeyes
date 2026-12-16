From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeReturn NativeAdequacy.

(* Allocation proceeds from the outermost caller inward. Its release
   order is the opposite between frames and unchanged within a frame. *)
Inductive stacked (base : heap_state) : heap_state -> list (loc * layout) -> Prop :=
| StackBase : stacked base base []
| StackPush hs hs' rest ls vs lys :
    stacked base hs rest ->
    Forall2 has_layout_loc ls lys ->
    Forall2 has_layout_val vs lys ->
    alloc_new_blocks hs StackAlloc ls vs hs' ->
    stacked base hs' (zip ls lys ++ rest).

Lemma stacked_pair base σ rest fn self obj a b hs :
  stacked base (st_heap σ) rest -> pair_layout fn ->
  pair_storage fn self obj σ a b hs ->
  stacked base hs (rf_locs (pair_frame fn a b) ++ rest).
Proof.
  intros Hstack Hlayout [Hl Ha]. unfold pair_frame, entered_frame. cbn [rf_locs].
  eapply StackPush; [exact Hstack|exact Hl| |exact Ha].
  unfold pair_layout in Hlayout. rewrite Hlayout.
  constructor; [apply val_of_loc_n_length|]. constructor; [apply val_of_loc_n_length|done].
Qed.

Section Slots.
  Context `{!heapG Σ}.

  Definition protected_slots (slots : list (loc * layout)) :=
    ([∗ list] s ∈ slots, s.1 ↦|s.2| ∗ freeable s.1 (ly_size s.2) StackAlloc)%I.

  Lemma protect_slots ls vs lys :
    Forall2 has_layout_loc ls lys -> Forall2 has_layout_val vs lys ->
    native_blocks StackAlloc ls vs -∗ protected_slots (zip ls lys).
  Proof.
    intros Hl. revert vs. induction Hl as [|l ly ls lys Hl Hls IH]; intros vs Hv.
    - inversion Hv; subst. rewrite /protected_slots /=. by iIntros "_".
    - inversion Hv as [|v ? vs' ? Hfit Htail]; subst.
      rewrite /native_blocks /protected_slots /=. iIntros "[[Hv Hf] Hrest]".
      iSplitL "Hv Hf"; last by iApply (IH with "Hrest").
      rewrite Hfit. iFrame "Hf". iExists v. by iFrame.
  Qed.

  Lemma protect_stack base top slots :
    stacked base top slots ->
    heap_state_ctx base ==∗ heap_state_ctx top ∗ protected_slots slots.
  Proof.
    induction 1 as [|hs hs' rest ls vs lys Hstack IH Hl Hv Ha].
    - rewrite /protected_slots /=. by iIntros "$ !>".
    - iIntros "Hheap". iMod (IH with "Hheap") as "[Hheap Hrest]".
      iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "Hheap") as "[Hheap Hnew]".
      iModIntro. rewrite /protected_slots big_sepL_app. iFrame "Hheap Hrest".
      by iApply (protect_slots _ _ _ Hl Hv with "Hnew").
  Qed.
End Slots.

(* A fact about the state at the end of all pending returns. This
   requires the intermediate heap to admit every requested free. *)
Definition unwinds slots (φ : val -> state -> Prop) v σ :=
  ∃ hs, free_blocks σ.(st_heap) StackAlloc slots hs ∧ φ v (entry_state σ hs).

Lemma unwinds_nil φ v σ : unwinds [] φ v σ <-> φ v σ.
Proof.
  split.
  - intros (hs & H & Hpost). inversion H; subst. by destruct σ.
  - intros H. exists (st_heap σ). split; first constructor. by destruct σ.
Qed.

Lemma free_prepend h k ls rest ht :
  free_blocks h k (ls ++ rest) ht ->
  ∃ mid, free_blocks h k ls mid ∧ free_blocks mid k rest ht.
Proof.
  revert h. induction ls as [|[l ly] ls IH]; intros h H.
  - exists h. by split; first constructor.
  - inversion H as [|? mid ? ? ? ? ? Hfree Htail]; subst.
    destruct (IH _ Htail) as (part & Hpart & Hend).
    exists part. split; last done. by econstructor.
Qed.

Lemma unwind_frame rf slots φ v σ :
  unwinds (rf.(rf_locs) ++ slots) φ v σ ->
  ∃ τ, released rf σ τ ∧ unwinds slots φ v τ.
Proof.
  intros (hs & H & Hpost). destruct (free_prepend _ _ _ _ _ H) as (mid & Hhead & Hrest).
  exists (entry_state σ mid). split; first by split. by exists hs.
Qed.

Lemma unwound_frame rf slots φ v σ τ :
  unwinds (rf.(rf_locs) ++ slots) φ v σ -> released rf σ τ -> unwinds slots φ v τ.
Proof.
  intros H [Hfree Htable]. destruct (unwind_frame _ _ _ _ _ H) as (υ & [Hυ Ht] & Hu).
  have -> : τ = υ.
  { have Hh := free_blocks_inj _ _ _ _ _ Hfree Hυ.
    destruct τ, υ. cbn in *. by subst. }
  exact Hu.
Qed.
