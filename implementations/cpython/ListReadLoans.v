From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool IndexLoans
  ListCells ListRows ListRuntime ListSlots ListGet ListSetWrite.

Local Open Scope Z_scope.

Section Loans.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).

  Lemma list_read_loans :
    ⊢ array_loans arrays runtime receiver alive address ListPayload.
  Proof.
    iIntros "!>" (p x w items i Hitems) "Hp Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hr with "Hseq Hp") as %[-> _].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    iAssert (∀ y, ⌜y ∈ items⌝ -∗ loc_in_bounds (ptr y) 0)%I as "#Hbounds".
    { iIntros (y Hy).
      iDestruct (expose_count _ _ _ _ _ (Hlive y Hy) with "Hcounts") as (k _) "[[Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iAssert (stored_list token ptr x header items -∗
      receiver (ptr x) x ∗ runtime w None)%I with
      "[Hp Hseq Hcounts Hupper Hpub Hrest Hreserve]" as "Hclose".
    { iIntros "Hentry". iFrame "Hp".
      iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hentry Hrest") as "Hrows".
      iExists roots, pool. by iFrame. }
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Htype & Hflags & (Hn & Hcap & Hitems) & Hslots)".
    iSplit.
    - iExists (ptr (sequence_class header)), flags. iFrame "Htype Hflags". iSplit; first done.
      iIntros "Htype Hflags". iApply "Hclose". iExists base, cap, flags. by iFrame.
    - iSplit.
      + iExists (list_size_cell (ptr x) (length items)). iFrame "Hn". iSplitR.
        { iIntros (get) "Hget". by iApply (read_list_size with "Hget"). }
        iIntros "Hn". iApply "Hclose". iExists base, cap, flags. by iFrame.
      + iIntros (y Hhit).
        have Hy := index_member _ _ _ Hhit.
        iPoseProof ("Hbounds" $! y with "[]") as "#Hb"; first done.
        iSplit.
        { iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
          iPureIntro. split; first by apply Hlive. change (1 ≤ (ptr y).2) in Hlo. lia. }
        iFrame "Hb".
        iExists (list_items (ptr x) base ∗ list_slots token base (ptr <$> items) cap)%I.
        iFrame "Hitems Hslots". iSplitR.
        { iIntros (a b iv Ha Hb' Hiv).
          have Hi0 : 0 ≤ i by rewrite /at_index in Hhit;
            destruct (i <? 0) eqn:Hi; [discriminate|by apply Z.ltb_ge].
          have Hlookup := at_index_lookup _ _ _ Hhit.
          iApply (read_allocated_item _ _ _ _ _ _ _ _ _ _ Ha Hb' Hiv Hi0).
          by rewrite list_lookup_fmap Hlookup. }
        iIntros "[Hitems Hslots]". iApply "Hclose". iExists base, cap, flags. by iFrame.
  Qed.
End Loans.
