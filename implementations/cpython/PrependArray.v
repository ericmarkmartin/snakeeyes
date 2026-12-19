From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import GCAllocRaw ListSlots ListSlotArray.

Local Open Scope Z_scope.

Section Array.
  Context `{!refinedcG Σ}.

  Definition pp_vector base x xs (storage : iProp Σ) : iProp Σ :=
    (pointer_array base 1 (x :: xs) ∗ (pointer_array base 1 (x :: xs) -∗ storage))%I.

  (* Split out the word for self and a byte region for exactly the
     tuple entries. The remainder of the allocation is hidden from
     the vector callback. An empty tuple still gets a valid address
     for the zero-byte copy. *)
  Lemma pp_open base xs n :
    (length xs ≤ n)%nat ->
    word_array base (S n) -∗
    base ↦|void*| ∗
    (∃ old, ⌜length old = length (list_bytes xs)⌝ ∗ (base offset{void*}ₗ 1) ↦ old) ∗
    (∀ x, base ↦ val_of_loc x -∗ (base offset{void*}ₗ 1) ↦ list_bytes xs -∗
      pp_vector base x xs (word_array base (S n))).
  Proof.
    iIntros (Hfit) "Hspace".
    iDestruct (heap_mapsto_layout_has_layout with "Hspace") as %Hbase.
    iDestruct (word_array_cons with "Hspace") as "[$ Htail]".
    iDestruct "Htail" as (data Hsize _) "Hdata".
    change (length data = 8 * n)%nat in Hsize.
    have Hlen := list_bytes_length xs.
    set m := length (list_bytes xs).
    have Htake : length (take m data) = m by rewrite length_take; subst m; lia.
    iEval (rewrite -{1}(take_drop m data) heap_mapsto_app Htake) in "Hdata".
    iDestruct "Hdata" as "[Hbytes Hrest]". iSplitL "Hbytes".
    { iExists (take m data). by iFrame. }
    iIntros (x) "Hx Hxs".
    have Hx : length (val_of_loc x) = 8%nat by apply val_of_loc_n_length.
    iDestruct (list_bytes_readonly base (x :: xs) Hbase with "[Hx Hxs]")
      as "[$ Hreturn]".
    { cbn [list_bytes]. rewrite heap_mapsto_app Hx. by iFrame. }
    iIntros "Hslots". iDestruct ("Hreturn" with "Hslots") as "Hprefix".
    iExists (list_bytes (x :: xs) ++ drop m data)%list. iSplit.
    { iPureIntro. rewrite /has_layout_val length_app list_bytes_length length_drop.
      change (8 * length (x :: xs) + (length data - m) = 8 * S n)%nat.
      rewrite length_cons. subst m. lia. }
    iSplit; first done.
    iEval (cbn [list_bytes]; rewrite heap_mapsto_app Hx) in "Hprefix".
    iDestruct "Hprefix" as "[Hx Hxs]".
    cbn [list_bytes]. rewrite -app_assoc !heap_mapsto_app Hx. by iFrame.
  Qed.
End Array.
