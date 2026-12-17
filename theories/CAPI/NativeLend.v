From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeCells.

(* Frame entry may extend a heap only at addresses that were free.
   Hence the caller may lend a readable cell to a callee, including
   the read lock count on the bytes of that cell. *)
Lemma allocating_cells h t k ls vs :
  alloc_new_blocks h k ls vs t -> h.(hs_heap) ⊆ t.(hs_heap).
Proof.
  induction 1 as [|h b t x v ls k vs Hx _ IH]; first done.
  trans b.(hs_heap); last done. rewrite map_subseteq_spec. intros p c Hc.
  inversion Hx as [? ? i ? ? al Hi Hid Hr Hempty]; subst.
  cbn [hs_heap]. unfold heap_alloc.
  destruct (decide (x.2 ≤ p < x.2 + length v)) as [Hp|Hp].
  - by rewrite (Hempty p Hp) in Hc.
  - have Hout : p < x.2 ∨ x.2 + length v ≤ p by lia.
    by rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hout).
Qed.

Lemma kept_bytes h t l v n :
  h ⊆ t -> stack_bytes l v n h -> stack_bytes l v n t.
Proof.
  intros Hsub (i & Hi & Hbytes). exists i. split; first done.
  intros p Hp. exact (lookup_weaken _ _ _ _ (Hbytes _ Hp) Hsub).
Qed.
