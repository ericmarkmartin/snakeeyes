From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text StringMutation.
From SnakeEyes.CPython Require Import IntegerCell IndexBounds UnicodeUnit UnicodeClass
  UnicodeRecord UnicodeReadAccess UnicodeWriteSlot.

Local Open Scope Z_scope.

Section Cells.
  Context `{!refinedcG Σ}.

  (* Unknown units are private writable storage. A known unit records
     both its code point and full ownership of its physical cell. *)
  Definition unicode_cell p c j (item : option Z) :=
    let q := new_end p c (Z.of_nat j) in
    let it := unit_type (class_width c) in
    match item with
    | None => q ↦|it_layout it|
    | Some ch => integer_field q it ch
    end%I.

  Definition unicode_cells p c (data : cells) :=
    (loc_in_bounds (new_start p c) 0 ∗ [∗ list] j ↦ item ∈ data, unicode_cell p c j item)%I.

  Lemma unicode_cells_at p c data i :
    in_range i (Z.of_nat (length data)) = true ->
    unicode_cells p c data -∗ writable_cell p c i ∗
      (∀ ch, written_cell p c i ch -∗ unicode_cells p c (replace_at data i (Some ch))).
  Proof.
    iIntros (Hi) "[#Hstart Hcells]".
    rewrite /in_range bool_decide_eq_true in Hi.
    have Hlt : (Z.to_nat i < length data)%nat by lia.
    destruct (proj2 (lookup_lt_is_Some data _) Hlt) as [item Hlookup].
    iDestruct (big_sepL_insert_acc (unicode_cell p c) _ _ _ Hlookup with "Hcells")
      as "[Hcell Hclose]".
    iSplitL "Hcell".
    - iFrame "Hstart". iEval (rewrite /unicode_cell Z2Nat.id; last lia) in "Hcell".
      destruct item; last done. by iApply (forget_integer with "Hcell").
    - iIntros (ch) "[_ Hcell]". rewrite /replace_at -insert_take_drop; last done.
      iFrame "Hstart". iApply "Hclose". by rewrite /unicode_cell Z2Nat.id; last lia.
  Qed.

  Lemma unicode_cells_publish p c (data : text) :
    unicode_cells p c (map Some data) -∗ unit_array (new_start p c) (class_width c) data.
  Proof.
    iIntros "[_ Hcells]". iEval (rewrite big_sepL_fmap) in "Hcells".
    iApply (big_sepL_impl with "Hcells"). iIntros "!>" (j ch Hj) "[%Halign Hcell]".
    iDestruct "Hcell" as (v Hv) "Hcell". iSplit; first done. iExists 1%Qp, v. by iFrame.
  Qed.
End Cells.
