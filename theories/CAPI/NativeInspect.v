From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeCells NativeAdequacy NativeInitialize.

(* Recover the precise bytes of a private variable, including its
   allocation identity and the absence of outstanding reads. *)
Lemma lookup_cells a i v h :
  heap_lookup a v (λ j, i = j) (λ lk, lk = RSt 0%nat) h ->
  cell_bytes a i 0 v h.
Proof.
  revert a. induction v as [|x v IH]; intros a H p Hp; first (simpl in Hp; lia).
  destruct H as [(j & lk & Hx & <- & ->) Hr].
  destruct (decide (p = a)) as [->|Hne].
  - by rewrite Hx Z.sub_diag.
  - specialize (IH _ Hr p ltac:(simpl in Hp; lia)). rewrite IH.
    replace (Z.to_nat (p - a)) with (S (Z.to_nat (p - Z.succ a))) by lia. done.
Qed.

Lemma lookup_stack l v h i :
  l.1 = ProvAlloc (Some i) ->
  heap_lookup_loc l v (λ lk, lk = RSt 0%nat) h -> stack_bytes l v 0 h.
Proof.
  intros Hi H. exists i. split; first done. apply lookup_cells.
  unfold heap_lookup_loc in H. rewrite Hi in H.
  revert H. generalize l.2 as a. induction v as [|x v IH]; first done.
  intros a [(j & lk & Hx & Heq & Hlk) Hr]. split; last by apply IH.
  exists j,lk. split; first done. by split; first congruence.
Qed.

Section Private.
  Context `{!heapG Σ}.

  Lemma inspect_private h l v :
    heap_state_ctx h -∗ l ↦ v -∗ ⌜stack_bytes l v 0 h.(hs_heap)⌝.
  Proof.
    iIntros "(_ & Hheap & _) Hl".
    iDestruct (heap_mapsto_has_alloc_id with "Hl") as %(i & Hi).
    iDestruct (heap_mapsto_lookup_1 (λ lk, lk = RSt 0%nat) with "Hheap Hl") as %H; first done.
    iPureIntro. by eapply lookup_stack.
  Qed.

  Lemma inspect_blocks h kind ls vs :
    heap_state_ctx h -∗ native_blocks kind ls vs -∗
    ⌜Forall2 (λ l v, stack_bytes l v 0 h.(hs_heap)) ls vs⌝.
  Proof.
    iIntros "Hheap Hls". iInduction ls as [|l ls] "IH" forall (vs).
    - iDestruct (big_sepL2_nil_inv_l with "Hls") as %->. iPureIntro. constructor.
    - iDestruct (big_sepL2_cons_inv_l with "Hls") as (v vs' ->) "[[Hl _] Hls]".
      iDestruct (inspect_private with "Hheap Hl") as %Hhere.
      iDestruct ("IH" with "Hheap Hls") as %Htail. by iPureIntro; constructor.
  Qed.

  (* The two ghost updates match the two non-atomic store steps.
     The metadata, allocation identity and all other cells survive. *)
  Lemma store_private h l old v :
    length v = length old ->
    heap_state_ctx h -∗ l ↦ old ==∗
      heap_state_ctx (local_update h l old v) ∗ l ↦ v.
  Proof.
    iIntros (Hlen) "(%Hinv & Hheap & Hmeta) Hl".
    iMod (heap_write_na _ _ _ v (eq_sym Hlen) with "Hheap Hl") as (Hread) "[Hheap Hnext]".
    iMod ("Hnext" with "Hheap") as (Hlock) "[Hheap Hl]".
    iModIntro. iFrame. iPureIntro.
    pose (locked := {| hs_heap := heap_upd l old (λ _, WSt) h.(hs_heap);
                       hs_allocs := h.(hs_allocs) |}).
    unfold local_update, heap_upd.
    eapply (heap_update_heap_state_invariant locked); [|exact Hlock|done|done].
    unfold locked, heap_upd. eapply (heap_update_heap_state_invariant h);
      [done|exact Hread|done|done].
  Qed.
End Private.

Lemma inspect_valid h (P : Prop) :
  heap_state_invariant h ->
  (∀ `{!heapG nativeΣ}, heap_state_ctx h ==∗ ⌜P⌝) -> P.
Proof.
  intros Hinv H. apply (pure_soundness (PROP:=iProp nativeΣ)).
  iApply bupd_elim. iMod (initialize_from h {| st_heap := h; st_fntbl := ∅ |} StackAlloc [] []
    Hinv (AllocNewBlock_nil _ _)) as (G) "([Hheap _] & _)".
  by iApply H.
Qed.
