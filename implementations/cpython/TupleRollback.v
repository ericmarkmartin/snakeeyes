From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import SizeDispatch Payload Increment CountWord GCReference ObjectDropType
  GCLinks GCTrackFrame GCTrack ListFreelist TupleNewFrame TuplePushFrame TupleFreeCode
  TupleFreeFrame TupleReturnCache TupleVacantDrop PrivateRelease.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition rollback_entries e push api :=
    (private_drop_entries api (td_runtime e) (td_type e) ∗ vacant_drop_entries e push)%I.

  Definition rollback_fields e push t b :=
    (drop_budget t b ∗ destructor_slot (push_base push) (td_self e) ∗
      tracer_disabled (td_runtime e))%I.

  Definition cleared_tuple_block p cls n :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗ low_count p 1 ∗ upper_half p ∗
      object_type p cls ∗ var_size p n ∗ tuple_cleared p n)%I.

  (* Cancel an unpublished PyTuple_New. The caller can frame the
     pending exception, including its owned reference, across this
     entire call. No consumed slot can run user code on this path. *)
  Theorem wp_tuple_rollback e push api t interp p n k next b succ pred :
    1 ≤ n ≤ 20 -> 0 ≤ k < 2000 -> 50 < b ->
    rollback_entries e push api -∗ rollback_fields e push t b -∗
    freelist_context (push_tls push) t interp -∗
    low_count (push_base push) (max_int u32) -∗ tuple_bucket_cells interp n k next -∗
    insertion Pointer succ pred p -∗ cleared_tuple_block p (push_base push) n -∗
    WP call_ptr api p {{ _,
      rollback_fields e push t b ∗ freelist_context (push_tls push) t interp ∗
      low_count (push_base push) (max_int u32) ∗ tuple_bucket_cells interp n (k+1) p ∗
      gc_tail succ pred ∗ cached_tuple_block p (push_base push) n next }}.
  Proof.
    iIntros (Hn Hk Hb) "[Hentries Hdrop] (Hbudget & Hslot & Htrace) Hctx Hcls Hbucket Hgc
      (#Hp & Hlo & Hhi & Htype & Hsize & Hslots)".
    iApply (wp_drop_private with "Hentries Hlo Hhi Htype Hslot Htrace").
    iIntros "Hspace Htype Hslot Htrace".
    iPoseProof (wp_vacant_tupledealloc _ _ _ _ _ _ _ _ _ _ _ Hn Hk Hb with
      "Hdrop Hctx Hbudget Hcls Hbucket Hgc Hp Hspace Htype Hsize Hslots") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (v) "(Hctx & Hbudget & Hcls & Hbucket & Htail & Hcached)". by iFrame.
  Qed.
End Drop.
