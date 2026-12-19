From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import GCAllocRaw ListReverseOps TupleSlots VectorOneFrame.

Local Open Scope Z_scope.

(* The allocation base and the address supplied to a vector callback
   differ by one word. In particular, kwargs start at dst + nargs. *)
Definition su_dst base := base offset{void*}ₗ 1.
Definition su_kw_at dst (n : nat) := dst offset{void*}ₗ n.

Lemma su_prefix base : su_dst base offset{void*}ₗ (-1) = base.
Proof. by rewrite /su_dst offset_loc_offset_loc offset_loc_0. Qed.

Section Space.
  Context `{!refinedcG Σ}.

  Lemma su_inline base n : word_array base n -∗ inline_space base n.
  Proof.
    revert base. induction n as [|n IH]; iIntros (base) "H"; first done.
    iDestruct (word_array_cons with "H") as "[$ H]".
    by iApply (IH with "H").
  Qed.

  Lemma su_split dst n m :
    inline_space dst (n+m) -∗ inline_space dst n ∗ inline_space (su_kw_at dst n) m.
  Proof.
    rewrite /su_kw_at. revert dst.
    induction n as [|n IH]; iIntros (dst) "H".
    - by rewrite offset_loc_0 /= left_id.
    - rewrite offset_loc_S. iDestruct "H" as "[Hdst H]".
      iDestruct (IH with "H") as "[Hpos Hkw]". by iFrame.
  Qed.

  (* Both starts are legal even when one points just past the last
     cell. The unused prefix is kept byte for byte. *)
  Lemma su_partition base n m :
    word_array base (S (n + m)) -∗
    loc_in_bounds (su_dst base) 0 ∗
    loc_in_bounds (su_kw_at (su_dst base) n) 0 ∗
    inline_space (su_dst base) n ∗ inline_space (su_kw_at (su_dst base) n) m ∗
    ∃ bytes, oa_scratch base bytes.
  Proof.
    iIntros "Hmem".
    iPoseProof (word_array_bounds with "Hmem") as "#Hb".
    iSplit; first by iApply (slice_bound base (S (n+m)) 1 ltac:(lia) with "Hb").
    iSplit.
    { rewrite /su_kw_at /su_dst offset_loc_offset_loc.
      by iApply (slice_bound base (S (n+m)) (1+n) ltac:(lia) with "Hb"). }
    iDestruct (word_array_cons with "Hmem") as "[Hword Hspace]".
    iDestruct (su_inline (su_dst base) (n+m) with "Hspace") as "Hspace".
    iDestruct (su_split _ n m with "Hspace") as "[$ $]".
    iDestruct "Hword" as (bytes Hv Hl) "Hword". iExists bytes. by iFrame.
  Qed.
End Space.
