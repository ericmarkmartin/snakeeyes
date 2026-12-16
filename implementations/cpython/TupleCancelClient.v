From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binding CheckedPointer.
From SnakeEyes.Examples.Construction Require Import Code Cancel.
From SnakeEyes.CPython Require Import Increment GCInterpreter GCTrackFrame ListFreelist
  TuplePoolFrame TuplePushFrame TupleFreeFrame TupleReturnCache TupleRollback TupleObtain.

Local Open Scope Z_scope.

Section Cancel.
  Context `{!refinedcG Σ}.

  Definition cancel_entries e push track client :=
    (∃ make new drop cache alloc a,
      ⌜tc_tls cache = thread_tls track ∧ push_tls push = thread_tls track⌝ ∗
      fntbl_entry client (impl_client_tuple_cancel drop make) ∗
      fntbl_entry make (impl_client_tuple_new new) ∗
      obtain_entries cache alloc a track (td_runtime e) new ∗ rollback_entries e push drop)%I.

  Definition cancel_state e push track t interp b head tail n k p next :=
    (rollback_fields e push t b ∗ low_count (push_base push) (max_int u32) ∗
      freelist_context (thread_tls track) t interp ∗ generation_field interp head ∗
      gc_tail head tail ∗ tuple_bucket_cells interp n k p ∗
      cached_tuple_block p (push_base push) n next)%I.

  (* The same owned bucket and collector links appear on both sides.
     This entails repeatability without assuming a second allocation
     ticket or an idealized cache implementation. *)
  Theorem wp_client_tuple_cancel e push track client t interp b head tail n k p next iv :
    val_to_Z iv i64 = Some n -> 1 ≤ n ≤ 20 -> 1 ≤ k ≤ 2000 -> 50 < b ->
    cancel_entries e push track client -∗ cancel_state e push track t interp b head tail n k p next -∗
    WP Call (Val client) [Val iv] {{ v, ⌜v = i2v 0 i32⌝ ∗
      cancel_state e push track t interp b head tail n k p next }}.
  Proof.
    iIntros (Hv Hn Hk Hb) "Hentries ((Hb & Hslot & Htracer) & Hcls & Hctx & Hgen & Htail & Hk & Hblock)".
    iDestruct "Hentries" as (make new drop cache alloc a [Hpop Hpush])
      "(Hfn & Hmake & Hnew & Hdrop)".
    iApply (wp_cancel_calls _ _ _ _ _ _ Hv with "Hfn").
    iApply (wp_forward_scalar _ _ _ _ _ _ Hv with "Hmake").
    iPoseProof (wp_obtain_tuple _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpop Hv Hn
      (proj1 Hk) with "Hnew Htracer Hctx Hgen Htail Hk Hblock") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hval & Htracer & Hctx & Hgen & Hgc & Hk & Hblock)".
    destruct Hval as [-> Hnz]. iRight. iExists p. iSplit; first by rewrite /pointer_value val_to_of_loc.
    iAssert (loc_in_bounds p 0) as "#Hbound".
    { iDestruct "Hblock" as "[#Hp _]". iApply (loc_in_bounds_shorten with "Hp"). lia. }
    iSplitR; first by iApply wp_if_precond_alloc.
    iEval (rewrite -Hpush) in "Hctx".
    iPoseProof (wp_tuple_rollback e push drop t interp p n (k-1) next b head tail
      Hn ltac:(lia) Hb with "Hdrop [$Hb $Hslot $Htracer] Hctx Hcls Hk Hgc Hblock") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (u) "(Hfields & Hctx & Hcls & Hk & Htail & Hblock)".
    replace (k - 1 + 1) with k by lia. rewrite /cancel_state -Hpush. by iFrame.
  Qed.
End Cancel.
