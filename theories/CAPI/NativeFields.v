From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeCells NativeWrite NativeInspect NativeLend.

(* A stack slot cannot overlap an observed byte of a heap or global
   allocation. Reading the allocation kind from the provenance table
   suffices even when the two pointers have the same numerical offset. *)
Definition block_kind (h : heap_state) (l : loc) k :=
  ∃ i al, l.1 = ProvAlloc (Some i) ∧ h.(hs_allocs) !! i = Some al ∧ al.(al_kind) = k.

Definition field_bytes h l v :=
  stack_bytes l v 0 h.(hs_heap) ∧ ∃ k, block_kind h l k ∧ k ≠ StackAlloc.

Definition keeps_fields h t := ∀ l v, field_bytes h l v -> field_bytes t l v.

Lemma inspect_kind `{!heapG Σ} h l n k :
  heap_state_ctx h -∗ freeable l n k -∗ ⌜block_kind h l k⌝.
Proof.
  rewrite freeable_eq. iIntros "(_ & _ & Hmeta & _) H".
  iDestruct "H" as (i Hi) "[Hrange _]".
  iDestruct (alloc_meta_lookup with "Hmeta Hrange") as %(al & Ha & _ & Hk).
  iPureIntro. exists i,al. by split; last split.
Qed.

Lemma fields_grow h t :
  h.(hs_heap) ⊆ t.(hs_heap) -> h.(hs_allocs) ⊆ t.(hs_allocs) -> keeps_fields h t.
Proof.
  intros Hbytes Hmore l v [Hread (k & (i & al & Hi & Ha & Hk) & Hkind)].
  split; first by eapply kept_bytes.
  exists k. split; last done. exists i,al. split; first done.
  split; last done. by eapply lookup_weaken.
Qed.

Lemma separate_kinds h l v a data k :
  stack_bytes l v 0 h.(hs_heap) -> block_kind h l StackAlloc ->
  stack_bytes a data 0 h.(hs_heap) -> block_kind h a k -> k ≠ StackAlloc ->
  ∀ p, a.2 ≤ p < a.2 + length data -> p < l.2 ∨ l.2 + length v ≤ p.
Proof.
  intros (i & Hi & Hv) (x & ax & Hx & Hax & Hstack)
    (j & Hj & Hd) (y & ay & Hy & Hay & Hk) Hne p Hp.
  destruct (decide (l.2 ≤ p < l.2 + length v)) as [Hq|Hq]; last lia.
  specialize (Hd _ Hp). rewrite (Hv _ Hq) in Hd. congruence.
Qed.

Lemma fields_stored σ l old v :
  length old = length v -> stack_bytes l old 0 σ.(st_heap).(hs_heap) ->
  block_kind σ.(st_heap) l StackAlloc ->
  keeps_fields σ.(st_heap) (updated l old v σ).(st_heap).
Proof.
  intros Hlen Hread Hkind a data [Hbytes (k & Hk & Hne)].
  split; last by exists k.
  have Hsep := separate_kinds _ _ _ _ _ _ Hread Hkind Hbytes Hk Hne.
  destruct Hbytes as (i & Hi & Hdata). exists i. split; first done.
  intros p Hp. specialize (Hsep _ Hp).
  cbn [updated locked heap_fmap st_heap hs_heap]. unfold heap_upd.
  rewrite !heap_update_lookup_not_in_range; [by apply Hdata|lia|lia].
Qed.

Lemma fields_retired h t slots :
  free_blocks h StackAlloc slots t -> keeps_fields h t.
Proof.
  intros H. remember StackAlloc as kind eqn:Hkind.
  induction H as [|h b t l ly k slots Hfree _ IH]; subst; first by intros a v.
  intros a data [Hbytes (k & Hk & Hne)]. apply IH; first done.
  inversion Hfree as [? ? i ? ? v live dead Hi Hlive Hlen Hlook]; subst.
  have Hstack : block_kind h l StackAlloc by exists i,live.
  have Hread := lookup_stack _ _ _ _ Hi Hlook.
  have Hsep := separate_kinds _ _ _ _ _ _ Hread Hstack Hbytes Hk Hne.
  split.
  - destruct Hbytes as (j & Hj & Hdata). exists j. split; first done. intros p Hp.
    specialize (Hsep _ Hp). cbn [hs_heap].
    rewrite heap_free_lookup_not_in_range; first by apply Hdata. rewrite -Hlen.
    unfold addr in Hsep. lia.
  - exists k. split; last done. destruct Hk as (j & al & Hj & Ha & Hk).
    have Hdiff : i ≠ j.
    { intros ->. rewrite Ha in Hlive. injection Hlive as ->. by subst k. }
    exists j,al. split; first done. cbn [hs_allocs]. by rewrite lookup_insert_ne.
Qed.
