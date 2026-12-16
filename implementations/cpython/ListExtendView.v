From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck ListCells ListSlots
  ListSlotArray ListResizeFrame ListRows ListExtendSource.

Local Open Scope Z_scope.

Section SourceView.
  Context `{!refinedcG Σ}.

  (* A pointer array on this target occupies eight bytes per element.
     Addressability alone implies the sum of any two lengths fits i64.
     No allocator-specific signed-size restriction is needed. *)
  Lemma pointer_array_half_bound base frac xs :
    pointer_array base frac xs -∗ ⌜Z.of_nat (length xs) ≤ max_int i64 / 2⌝.
  Proof.
    iIntros "Harray". destruct (decide (xs = [])) as [->|Hxs]; first done.
    iDestruct (pointer_array_bounds _ _ _ Hxs with "Harray") as "#Hbound".
    iDestruct (loc_in_bounds_ptr_in_range with "Hbound") as %[Hlow Hhigh].
    iPureIntro. change (1 ≤ base.2) in Hlow.
    change (base.2 + Z.of_nat (8 * length xs) ≤ 2^64 - 2) in Hhigh.
    change (Z.of_nat (length xs) ≤ (2^63-1)/2). lia.
  Qed.

  Definition extension_payload is_list q src frac (ys : list loc) :=
    if decide (ys = []) then emp%I else
      (source_items is_list q src ∗ pointer_array src frac ys)%I.

  Definition extension_view is_list q t flags src frac (ys : list loc) :=
    (⌜feature flags (1 ≪ 25) = is_list⌝ ∗ source_fields q t flags ∗
     source_length is_list q (length ys) ∗ extension_payload is_list q src frac ys)%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma slots_half_bound base xs cap :
    list_slots token base xs cap -∗ ⌜Z.of_nat (length xs) ≤ max_int i64 / 2⌝.
  Proof.
    iIntros "Hslots". iDestruct (list_slots_readonly with "Hslots") as "[Harray _]".
    by iApply (pointer_array_half_bound with "Harray").
  Qed.

  Context `{Countable Id}.
  Variable ptr : Id -> loc.

  Lemma list_extension_view y header ys :
    stored_list token ptr y header ys -∗
    ∃ src flags, extension_view true (ptr y) (ptr (sequence_class header)) flags src 1%Qp (ptr <$> ys) ∗
      (extension_view true (ptr y) (ptr (sequence_class header)) flags src 1%Qp (ptr <$> ys) -∗
        stored_list token ptr y header ys).
  Proof.
    iIntros "Hsource".
    iDestruct "Hsource" as (src cap flags Hflag) "(Htype & Hflags & (Hsize & Hcap & Hitems) & Hslots)".
    iExists src, flags. rewrite /extension_view /extension_payload length_fmap.
    destruct (decide ((ptr <$> ys) = [])) as [Hempty|Hnonempty].
    - iSplitL "Htype Hflags Hsize"; first by iFrame.
      iIntros "(_ & [Htype Hflags] & Hsize & _)".
      iExists src, cap, flags. by iFrame.
    - iDestruct (list_slots_readonly with "Hslots") as "[Harray Hrestore]".
      iSplitL "Htype Hflags Hsize Hitems Harray".
      { by iFrame. }
      iIntros "(_ & [Htype Hflags] & Hsize & Hpayload)".
      iDestruct "Hpayload" as "[Hitems Harray]".
      iPoseProof ("Hrestore" with "Harray") as "Hslots".
      iExists src, cap, flags. by iFrame.
  Qed.
End SourceView.
