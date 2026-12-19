From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import InitStorage ListSlots PrependCopy VectorDispatchFrame.

Local Open Scope Z_scope.

Section Loans.
  Context `{!refinedcG Σ}.

  (* In the empty case the array predicate alone forgets that its
     base is a valid address. Retain the bound to make both directions
     hold for every tuple length. *)
  Lemma bc_bytes base q xs :
    has_layout_loc base void* ->
    base ↦{q} list_bytes xs ⊣⊢ loc_in_bounds base 0 ∗ pointer_array base q xs.
  Proof.
    revert base. induction xs as [|x xs IH]; intros base Hbase.
    - by rewrite pointer_array_nil right_id /= heap_mapsto_nil.
    - cbn [list_bytes]. rewrite heap_mapsto_app pointer_array_cons.
      have Hlen : length (val_of_loc x) = ly_size (void*) by apply val_of_loc_n_length.
      have Hnext : has_layout_loc (base offset{void*}ₗ 1) void*.
      { by apply has_layout_loc_offset_loc; first exists 1. }
      rewrite Hlen -offset_loc_1 (IH _ Hnext). iSplit.
      + iIntros "[Hx [_ Hxs]]". iSplit.
        { by iApply (heap_mapsto_loc_in_bounds_0 with "Hx"). }
        by iFrame.
      + iIntros "(_ & _ & Hx & Hxs)".
        iPoseProof (heap_mapsto_loc_in_bounds with "Hx") as "#Hb".
        iFrame "Hx Hxs". iEval (rewrite Hlen) in "Hb".
        iApply (loc_in_bounds_offset with "Hb"); first done.
        * change (base.2 ≤ base.2 + 8). lia.
        * change (base.2 + 8 + 0 ≤ base.2 + 8). lia.
  Qed.

  Lemma bc_tuple_loan a q xs :
    pp_tuple a q xs -∗ pointer_array (pp_source a) q xs ∗
      (pointer_array (pp_source a) q xs -∗ pp_tuple a q xs).
  Proof.
    iIntros "(Hheader & Hsize & Hitems)".
    iAssert (⌜has_layout_loc (pp_source a) void*⌝)%I as %Hlayout.
    { iDestruct "Hsize" as "(_ & %Halign & _)".
      change (has_layout_loc (a +ₗ 16) void*) in Halign.
      have Hnext := next_word_aligned _ Halign. rewrite shift_loc_assoc in Hnext.
      done. }
    iEval (rewrite bc_bytes; last done) in "Hitems".
    iDestruct "Hitems" as "[Hb $]". iIntros "Harray". iFrame "Hheader Hsize".
    rewrite bc_bytes; last done. by iFrame.
  Qed.

  (* No offset flag, no self insertion. A getter can return any
     callable, whose positional arguments are the original tuple. *)
  Definition bc_direct (fn p a : loc) q xs (Φ : val -> iProp Σ) :=
    (∀ u, ⌜val_to_Z u u64 = Some (Z.of_nat (length xs))⌝ -∗
      pp_tuple a q xs -∗ WP vector_public fn p (pp_source a) u NULL_loc {{ Φ }})%I.

  Lemma bc_lend fn p a q xs Φ :
    (∀ u, ⌜val_to_Z u u64 = Some (Z.of_nat (length xs))⌝ -∗
      pointer_array (pp_source a) q xs -∗
      WP vector_public fn p (pp_source a) u NULL_loc {{ r,
        pointer_array (pp_source a) q xs ∗ (pp_tuple a q xs -∗ Φ r) }}) -∗
    bc_direct fn p a q xs Φ.
  Proof.
    iIntros "Hcall" (u Hu) "Htuple".
    iDestruct (bc_tuple_loan with "Htuple") as "[Harray Hreturn]".
    iApply (wp_wand with "(Hcall [] Harray)"); first done.
    iIntros (r) "[Harray Hnext]". by iApply ("Hnext" with "(Hreturn Harray)").
  Qed.
End Loans.
