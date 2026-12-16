From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CPython Require Import CFunctionStorage GCReference GCHeader GCNew GCFunction GCLinks.

Local Open Scope Z_scope.

Definition gc_object m := m +ₗ 16.
Definition method_words c : nat := if c is DefiningClass then 10 else 9.

Lemma gc_object_head p : gc_object (gc_head p) = p.
Proof. rewrite /gc_object /gc_head offset_loc_sz1; last done. by rewrite shift_loc_assoc shift_loc_0. Qed.

Lemma gc_head_object m : gc_head (gc_object m) = m.
Proof. rewrite /gc_object /gc_head offset_loc_sz1; last done. by rewrite shift_loc_assoc shift_loc_0. Qed.

Lemma method_request_size c :
  Z.of_nat (ly_size (mk_array_layout void* (method_words c))) = 16 + function_size c.
Proof. by destruct c. Qed.

Section Raw.
  Context `{!refinedcG Σ}.

  Definition prefix_space p : iProp Σ :=
    (loc_in_bounds (gc_head p) 16 ∗ gc_head p ↦|void*| ∗ (gc_head p +ₗ 8) ↦|void*|)%I.

  Definition word_array m n : iProp Σ := m ↦|mk_array_layout void* n|.

  Lemma word_array_cons m n :
    word_array m (S n) -∗ m ↦|void*| ∗ word_array (m +ₗ 8) n.
  Proof.
    iIntros "Hwords". iDestruct "Hwords" as (v Hv Hm) "Hwords".
    have Hlen : length v = (8 * S n)%nat by exact Hv.
    have Htake : length (take 8 v) = 8%nat by rewrite length_take Hlen; lia.
    have Hdrop : length (drop 8 v) = (8 * n)%nat by rewrite length_drop Hlen; lia.
    iAssert (m ↦ (take 8 v ++ drop 8 v))%I with "[Hwords]" as "Hwords"; first by rewrite take_drop.
    iEval (rewrite heap_mapsto_app Htake) in "Hwords".
    iDestruct "Hwords" as "[Hfirst Hrest]". iSplitL "Hfirst".
    - iExists (take 8 v). by iFrame.
    - iExists (drop 8 v). iFrame. iSplit; first done.
      iPureIntro. apply (has_layout_loc_ly_mult_offset m void* n); [by exists 1|exact Hm].
  Qed.

  Lemma word_array_cons_at m off n :
    word_array (m +ₗ off) (S n) -∗ (m +ₗ off) ↦|void*| ∗ word_array (m +ₗ (off + 8)) n.
  Proof. by rewrite -shift_loc_assoc; iApply word_array_cons. Qed.

  Lemma word_array_bounds m n :
    word_array m n -∗ loc_in_bounds m (8 * n).
  Proof.
    iIntros "Hwords". iDestruct "Hwords" as (v Hv Hm) "Hwords".
    have Hlen : length v = (8 * n)%nat by exact Hv.
    rewrite -Hlen. by iApply heap_mapsto_loc_in_bounds.
  Qed.

  Definition gc_payload p (n : nat) : iProp Σ :=
    (loc_in_bounds p (16 + 8 * n) ∗ word_array (p +ₗ 16) n)%I.

  (* Plain GC objects start with two links, a count and a type word.
     Splitting these four words does not inspect the payload. *)
  Lemma gc_word_memory m n :
    word_array m (4 + n)%nat -∗
    prefix_space (gc_object m) ∗ raw_block (λ p, gc_payload p n) (gc_object m).
  Proof.
    iIntros "Hwords".
    iAssert (loc_in_bounds m (8 * (4 + n))) as "#Hb";
      first by iApply (word_array_bounds with "Hwords").
    iAssert (loc_in_bounds (gc_object m) (16 + 8 * n)) as "#Hp".
    { iApply (loc_in_bounds_offset with "Hb"); first done. all: destruct m; simpl; lia. }
    iAssert (loc_in_bounds (gc_object m) 16) as "#Hbase".
    { iApply (loc_in_bounds_shorten with "Hp"). lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hnz _].
    change (1 ≤ (gc_object m).2) in Hnz.
    iDestruct (word_array_cons m (3 + n) with "Hwords") as "[Hnext Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hprev Hwords]".
    iSplitL "Hnext Hprev".
    { rewrite /prefix_space gc_head_object. iFrame.
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (word_array_cons (gc_object m) with "Hwords") as "[Hcount Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Htype Hwords]".
    iSplit; first by iPureIntro; lia.
    iSplitL "Htype"; first by iFrame "Hbase Htype".
    iSplitL "Hcount"; first by iFrame "Hbase Hcount".
    by iFrame "Hp Hwords".
  Qed.

  Lemma function_memory m c :
    word_array m (method_words c) -∗
    prefix_space (gc_object m) ∗ raw_block (λ p, blank_fields p ∗ class_field c p None) (gc_object m).
  Proof.
    iIntros "Hwords".
    pose k := if c is DefiningClass then 1%nat else 0%nat.
    have Hk : method_words c = (4 + (5 + k))%nat by destruct c.
    iEval (rewrite Hk) in "Hwords".
    iDestruct (gc_word_memory with "Hwords") as "[$ (%Hnz & $ & $ & #Hb & Hwords)]".
    iSplit; first done.
    iAssert (loc_in_bounds (gc_object m) 56) as "#Hp".
    { iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (word_array_cons_at with "Hwords") as "[Hdef Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hself Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hmodule Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hweak Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hvector Hwords]".
    iSplitR "Hwords"; first by iFrame "Hp Hdef Hself Hmodule Hweak Hvector".
    destruct c; try done. iDestruct (word_array_cons with "Hwords") as "[Hcls _]".
    by iFrame "Hb Hcls".
  Qed.
End Raw.
