From iris.algebra Require Import auth gmap.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeFraming NativeActivation.

(* A helper verified without any ownership of the caller's data
   can extend the allocation history. Carry such an extension into
   the next activation without discarding any suspended resources. *)
Section Growth.
  Context `{!heapG Σ}.

  Lemma add_cells h extra :
    extra ##ₘ h -> heap_ctx h ==∗ heap_ctx (extra ∪ h).
  Proof.
    induction extra as [|i x extra Hi IH] using map_ind.
    - rewrite left_id_L. by iIntros (_) "$".
    - intros [Hfresh Hdisj]%map_disjoint_insert_l. rewrite -insert_union_l.
      iIntros "Hh". iMod (IH Hdisj with "Hh") as "Hh".
      rewrite /heap_ctx to_heapUR_insert.
      iAssert (|==> own heap_heap_name (● <[i:=to_heap_cellR x]> (to_heapUR (extra ∪ h)) ⋅
        ◯ {[i := to_heap_cellR x]}))%I with "[Hh]" as "H".
      { iApply (own_update with "Hh"). apply auth_update_alloc, alloc_singleton_local_update.
        - apply lookup_to_heapUR_None. by apply lookup_union_None.
        - by destruct x as [id [|n] b]. }
      by iMod "H" as "[$ _]".
  Qed.

  Lemma extend_cells h t :
    h ⊆ t -> heap_ctx h ==∗ heap_ctx t.
  Proof.
    iIntros (Hsub) "Hh". have Hd : t ∖ h ##ₘ h by apply map_disjoint_difference_l1.
    rewrite -(map_difference_union h t Hsub) (map_union_comm h _ (symmetry Hd)).
    by iApply (add_cells with "Hh").
  Qed.

  Lemma extend_authority {V : Type} `{!ghost_mapG Σ alloc_id V}
      γ (m n : gmap alloc_id V) :
    m ⊆ n -> ghost_map_auth γ 1 m ==∗ ghost_map_auth γ 1 n.
  Proof.
    iIntros (Hsub) "Hm". have Hd : n ∖ m ##ₘ m by apply map_disjoint_difference_l1.
    iMod (ghost_map_insert_big _ Hd with "Hm") as "[Hm _]".
    rewrite (map_union_comm _ _ Hd) (map_difference_union _ _ Hsub). done.
  Qed.
End Growth.

Lemma activates_growth h t :
  extends_heap h t -> activation h t (λ φ, φ).
Proof.
  intros (Hbytes & Hallocs & Hinv) Σ G.
  iIntros "(_ & Hheap & Hmeta & Halive)".
  iMod (extend_cells _ _ Hbytes with "Hheap") as "Hheap".
  iMod (extend_authority _ _ _ (map_fmap_mono to_alloc_metaR _ _ Hallocs) with "Hmeta") as "Hmeta".
  iMod (extend_authority _ _ _ (map_fmap_mono al_alive _ _ Hallocs) with "Halive") as "Halive".
  iModIntro. iSplitL; last by iIntros (φ v) "$".
  rewrite /heap_state_ctx /alloc_meta_ctx /alloc_alive_ctx. by iFrame.
Qed.
