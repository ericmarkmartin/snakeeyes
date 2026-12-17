From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeCells NativeWrite NativeStart NativeAdequacy
  NativeInspect NativeActivation NativeFraming NativeFields.

Lemma offset_kind h l k off :
  block_kind h l k -> block_kind h (l +ₗ off) k.
Proof. intros (i & al & Hi & Ha). by exists i,al. Qed.

Lemma allocated_field h t k l (pre value rest : val) :
  heap_state_invariant h -> k ≠ StackAlloc ->
  alloc_new_block h k l (pre ++ value ++ rest) t ->
  field_bytes t (l +ₗ length pre) value.
Proof.
  intros Hvalid Hne Ha. apply (inspect_valid h _ Hvalid). intros G. iIntros "Hheap".
  have Halloc : alloc_new_blocks h k [l] [pre ++ value ++ rest] t.
  { eapply AllocNewBlock_cons; [done|constructor]. }
  iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Halloc with "Hheap") as "[Hheap [(Hl & Hfree) _]]".
  iDestruct (inspect_kind with "Hheap Hfree") as %Hkind.
  iEval (rewrite !heap_mapsto_app) in "Hl". iDestruct "Hl" as "(_ & Hfield & _)".
  iDestruct (inspect_private with "Hheap Hfield") as %Hread.
  iModIntro. iPureIntro. split; first done. exists k. by split; first apply offset_kind.
Qed.

(* A runtime service is allowed to update one of its private fields
   during a callback. The object lent by its caller is separate. Its
   bytes must still be there after every suspended return. *)
Lemma activation_store base start k l (pre old rest data value : val) p next σ v :
  heap_state_invariant base -> k ≠ StackAlloc ->
  alloc_new_blocks base k [l;p] [pre ++ old ++ rest;data] start ->
  activation start σ.(st_heap) next ->
  length value = length old ->
  let cell := l +ₗ length pre in
  let τ := updated cell old value σ in
  stack_bytes cell old 0 σ.(st_heap).(hs_heap) ∧
  field_bytes τ.(st_heap) cell value ∧ extends_heap base τ.(st_heap) ∧
  next (λ _, bytes_at p data) v τ.
Proof.
  intros Hbase Hne Ha Hact Hlen cell τ.
  apply (pure_soundness (PROP:=iProp nativeΣ)). iApply bupd_elim.
  iMod (initialize_frozen nativeΣ (entry_state σ base) Hbase)
    as (G) "([Hheap Hfn] & Hprev & _)".
  iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "Hheap")
    as "[Hheap [(Hl & Hfree) [(Hp & _) _]]]".
  iMod (Hact _ G with "Hheap") as "[Hheap Hresume]".
  iEval (rewrite !heap_mapsto_app) in "Hl". iDestruct "Hl" as "(_ & Hfield & _)".
  iDestruct (inspect_private with "Hheap Hfield") as %Hbefore.
  iMod (store_private _ _ _ value Hlen with "Hheap Hfield") as "[Hheap Hfield]".
  iDestruct (inspect_private with "Hheap Hfield") as %Hafter.
  iDestruct (inspect_kind with "Hheap Hfree") as %Hkind.
  iDestruct (observe_frozen with "Hheap Hprev") as %Hmore.
  iModIntro. rewrite bi.pure_and. iSplit; first done.
  rewrite bi.pure_and. iSplit.
  { iPureIntro. split; first done. exists k. by split; first apply offset_kind. }
  rewrite bi.pure_and. iSplit; first done.
  iSpecialize ("Hresume" $! (λ _, bytes_at p data) v with "[Hp]").
  { iIntros (s) "Hs". by iApply (observe_bytes with "Hs Hp"). }
  iApply ("Hresume" $! τ). iSplitL "Hheap"; done.
Qed.
