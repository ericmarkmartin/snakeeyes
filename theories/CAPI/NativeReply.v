From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeStart NativeLocals NativeCells NativeWrite
  NativeAdequacy NativeStackStorage NativeInspect NativeActivation NativeFraming NativeGrowth NativeFields.

(* Turn an arbitrary allocation choice at function entry into a
   suspended frame. Before the call the body may have written some
   locals. It has to account for the exact bytes it leaves behind. *)
Lemma prepare_activation fn vs σ args locals hs endh next (pre : Prop) :
  heap_state_invariant σ.(st_heap) ->
  frame_storage fn vs σ args locals hs ->
  (∀ `{!heapG Σ}, heap_state_ctx hs -∗
    native_blocks StackAlloc args vs -∗ native_blocks StackAlloc locals (local_values fn)
    ==∗ ⌜pre⌝ ∗ heap_state_ctx endh ∗ resumption next) ->
  pre ∧ activation σ.(st_heap) endh next.
Proof.
  intros Hvalid (_ & _ & mid & Hl & Ha) H.
  have Hdone : ∀ Σ (G : heapG Σ), @heap_state_ctx Σ G σ.(st_heap) ==∗
      ⌜pre⌝ ∗ @heap_state_ctx Σ G endh ∗ @resumption Σ G next.
  { intros Σ G. iIntros "Hbase".
    iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Hl with "Hbase") as "[Hmid Hlocals]".
    iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "Hmid") as "[Hheap Hargs]".
    by iApply (H with "Hheap Hargs Hlocals"). }
  split.
  - apply (inspect_valid _ _ Hvalid). intros G. iIntros "Hbase".
    by iMod (Hdone _ G with "Hbase") as "[$ _]".
  - intros Σ G. iIntros "Hbase". by iMod (Hdone _ G with "Hbase") as "[_ $]".
Qed.

Definition readable (ls : list loc) vs h :=
  Forall2 (λ l v, stack_bytes l v 0 h.(hs_heap)) ls vs.

(* The first local receives the callback result. The proof works
   for every bit pattern of the required width. The running machine
   chooses the value based on the callback's actual exit. A helper
   may run before release. Only an extension of the saved heap can
   be substituted for the post-store state. *)
Definition save_reply rf args vs l ly old (φ : observation_rule) v σ :=
  stack_bytes l old 0 σ.(st_heap).(hs_heap) ∧ block_kind σ.(st_heap) l StackAlloc ∧
  ∀ value, has_layout_val value ly ->
    let τ := updated l old value σ in
    readable args vs τ.(st_heap) ∧
    stack_bytes l value 0 τ.(st_heap).(hs_heap) ∧ heap_state_invariant τ.(st_heap) ∧
    ∀ h, extends_heap τ.(st_heap) h -> after_release rf φ v (entry_state τ h).

Lemma observe_save `{!heapG Σ} rf args vs types l ly old rest :
  rf.(rf_locs) = zip args types ++ (l,ly) :: rest ->
  Forall2 has_layout_loc args types -> Forall2 has_layout_val vs types ->
  has_layout_loc l ly -> has_layout_val old ly ->
  native_blocks StackAlloc args vs -∗ l ↦ old -∗ freeable l (length old) StackAlloc -∗
  protected_slots rest -∗ resumption (save_reply rf args vs l ly old).
Proof.
  iIntros (Hlocs Ha Hv Hl Ho) "Hargs Hl Hfree Hrest". iIntros (φ v) "Hobs".
  iIntros (σ) "[Hheap Hfn]".
  iDestruct (inspect_private with "Hheap Hl") as %Hbefore.
  iDestruct (inspect_kind with "Hheap Hfree") as %Hkind.
  rewrite /save_reply !bi.pure_and bi.pure_forall.
  iSplit; first done. iSplit; first done.
  iIntros (value). rewrite bi.pure_impl. iIntros (Hvalue).
  iApply bupd_elim.
  have Hlen : length value = length old by rewrite Hvalue Ho.
  iMod (store_private _ _ _ value Hlen with "Hheap Hl") as "[Hheap Hl]".
  iDestruct (inspect_private with "Hheap Hl") as %Hafter.
  iDestruct (inspect_blocks with "Hheap Hargs") as %Hargs.
  iAssert (protected_slots rf.(rf_locs)) with "[Hargs Hl Hfree Hrest]" as "Hslots".
  { rewrite Hlocs /protected_slots big_sepL_app big_sepL_cons.
    iSplitL "Hargs"; first by iApply (protect_slots _ _ _ Ha Hv with "Hargs").
    iFrame "Hrest". rewrite Ho. iFrame "Hfree". iExists value. by iFrame. }
  iDestruct (observe_release with "Hslots Hobs") as "Hrelease".
  iAssert (⌜heap_state_invariant (updated l old value σ).(st_heap)⌝)%I as %Hinv.
  { by iDestruct "Hheap" as "(% & _)". }
  iModIntro. rewrite !bi.pure_and bi.pure_forall.
  iSplit; first done. iSplit; first done. iSplit; first done.
  iIntros (h). rewrite bi.pure_impl. iIntros (Hmore).
  iApply bupd_elim.
  iMod (activates_growth _ _ Hmore _ _ with "Hheap") as "[Hheap _]".
  iModIntro. by iApply ("Hrelease" $! (entry_state σ h) with "[$Hheap $Hfn]").
Qed.
