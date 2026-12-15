From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.CAPI Require Import ObjectInit Memory.
From SnakeEyes.CPython Require Import GCLinks GCAllocRaw MemoryGC InitStorage GenericWorker GenericInstall.

Local Open Scope Z_scope.

(* The object body seen by the initializer excludes the prefix. *)
Definition body_layout l := InstanceLayout (basicsize l) (itemsize l) 0 0.
Definition gc_layout l := preheader l = 16 ∧ inline_bytes l = 0.

Lemma body_layout_fits l n :
  generic_fits c_target l n -> generic_fits c_target (body_layout l) n.
Proof.
  intros Hfit. destruct (generic_capacity _ _ _ Hfit) as (_ & _ & Hbody & Hmax).
  destruct Hfit as [(Ha & Hb & Hitem & _ & _ & Hbase) [Hn _]].
  split.
  - split; first done. split; first done. split; first done.
    split; first done. split; done.
  - split; first done.
    change (0 + body c_target l n + 0 ≤ size_limit c_target). lia.
Qed.

Lemma gc_total l n :
  generic_fits c_target l n -> gc_layout l -> body c_target l n + 16 ∈ u64.
Proof.
  intros Hfit [Hp Hi]. destruct (generic_capacity _ _ _ Hfit) as (_ & _ & _ & Hmax).
  have Hpos := proj1 (proj2 (generic_body_bounds _ _ Hfit)).
  change (ObjectInit.total c_target l n ≤ 2^63 - 1) in Hmax.
  rewrite /ObjectInit.total Hp Hi in Hmax.
  change (0 ≤ body c_target l n + 16 ≤ 2^64 - 1).
  lia.
Qed.

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition gc_body_ticket domain p bytes :=
    token domain (gc_head p) (16 + bytes)%nat.

  Lemma open_gc_body m data bytes :
    Z.of_nat (length data) = bytes + 16 -> 0 ≤ bytes ->
    owned_block (aligned_ticket token) ObjectDomain m data -∗
    prefix_space (gc_object m) ∗
    owned_block (aligned_ticket gc_body_ticket) ObjectDomain (gc_object m) (drop 16 data) ∗
    ⌜Z.of_nat (length (drop 16 data)) = bytes⌝.
  Proof.
    iIntros (Hlen Hpos) "[[%Hm Htoken] Hdata]".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
    iDestruct (split_word m data ltac:(lia) Hm with "Hdata") as "[Hnext Hdata]".
    have Hm8 := next_word_aligned m Hm.
    iDestruct (split_word _ (drop 8 data) ltac:(rewrite length_drop; lia) Hm8 with "Hdata")
      as "[Hprev Hdata]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hdata".
    rewrite /prefix_space gc_head_object. iFrame "Hnext Hprev". iSplitR.
    { iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iSplit; last by iPureIntro; rewrite length_drop; lia.
    rewrite /owned_block /aligned_ticket /gc_body_ticket gc_head_object length_drop.
    replace (16 + (length data - 16))%nat with (length data) by lia.
    iFrame "Htoken Hdata". iPureIntro. rewrite /gc_object.
    have Hm16 := next_word_aligned _ Hm8. by rewrite shift_loc_assoc in Hm16.
  Qed.
End Storage.
