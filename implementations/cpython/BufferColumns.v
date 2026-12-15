From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Ssize BufferLayout.
From SnakeEyes.CPython Require Import BufferVectors.

Local Open Scope Z_scope.

(* A supplied descriptor array is nonempty. A zero-dimensional
   geometry represents all three array fields by null pointers. *)
Lemma supplied_axes g : valid_geometry g ->
  shape g <> Some [] /\ strides g <> Some [] /\ suboffsets g <> Some [].
Proof.
  intros [_ [_ Hg]]. destruct (shape g) as [axes|].
  - destruct Hg as (Hlen & Hnz & _ & _ & Hg).
    split; first by injection 1 as ->; simpl in Hlen; lia.
    destruct (strides g) as [steps|].
    + destruct Hg as [Hsteps Hsub]. split; first by injection 1 as ->; simpl in Hsteps; lia.
      destruct (suboffsets g) as [sub|]; last by discriminate.
      by injection 1 as ->; simpl in Hsub; lia.
    + rewrite Hg. split; discriminate.
  - destruct Hg as (-> & -> & _). repeat split; discriminate.
Qed.

Section Columns.
  Context `{!refinedcG Σ}.

  Definition column_parts l p i step xs : iProp Σ :=
    (pointer_cell l p ∗
      match xs with
      | None => ⌜p = NULL_loc⌝
      | Some ns => loc_in_bounds p 0 ∗ axis_vector (axis_number 1) p i step ns
      end)%I.

  Definition column_loan (R : iProp Σ) l i step xs : iProp Σ :=
    (□ (R -∗ ∃ p, column_parts l p i step xs ∗ (column_parts l p i step xs -∗ R)))%I.

  Lemma array_column l xs :
    xs <> Some [] ->
    array_field l xs -∗
    ∃ p, column_parts l p 0 1 xs ∗ (column_parts l p 0 1 xs -∗ array_field l xs).
  Proof.
    intros Hvalid. destruct xs as [ns|].
    - iDestruct 1 as (p Hp) "[Hptr Hns]".
      iAssert (loc_in_bounds p 0) as "#Hbounds".
      { destruct ns as [|n tail]; first done.
        iDestruct "Hns" as "[Hbounds _]". iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
      iDestruct (open_numbers 1 p 0 ns with "[Hns]") as "[Hns Hclose]".
      { by rewrite /axis_address offset_loc_0. }
      iExists p. iFrame "Hptr Hbounds Hns". iIntros "(Hptr & _ & Hns)".
      iExists p. iFrame "Hptr". iSplit; first done.
      iPoseProof ("Hclose" with "Hns") as "Hns". by rewrite /axis_address offset_loc_0.
    - iIntros "Hptr". iExists NULL_loc. iSplitL; first by iFrame. by iIntros "[$ _]".
  Qed.

  Lemma inline_column l cell n xs :
    xs <> Some [] ->
    number cell n -∗ inline_array l cell n xs -∗
    ∃ p, column_parts l p 0 1 xs ∗
      (column_parts l p 0 1 xs -∗ number cell n ∗ inline_array l cell n xs).
  Proof.
    iIntros (Hvalid) "Hn [Harray|[%Heq Hpointer]]".
    - iDestruct (array_column _ _ Hvalid with "Harray") as (p) "[Hp Hclose]".
      iExists p. iFrame "Hp". iIntros "Hp". iFrame "Hn". iLeft. by iApply "Hclose".
    - subst xs. iDestruct "Hn" as (v [Hl Hv]) "Hn".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hn") as "#Hbounds".
      iExists cell. rewrite /column_parts /= /axis_address offset_loc_0.
      iSplitL; first by iFrame "Hpointer Hbounds"; iExists v; iFrame.
      iIntros "(Hptr & _ & (_ & Hn) & _)". iFrame "Hn". iRight. by iFrame.
  Qed.

  Lemma column_tail R l i step n ns :
    column_loan R l i step (Some (n :: ns)) -∗ column_loan R l (i + step) step (Some ns).
  Proof.
    iIntros "#Hloan !> HR". iDestruct ("Hloan" with "HR") as (p) "[(Hptr & #Hb & Hn & Hns) Hclose]".
    iExists p. iFrame "Hptr Hb Hns". iIntros "(Hptr & _ & Hns)".
    by iApply ("Hclose" with "[$Hptr $Hb $Hn $Hns]").
  Qed.

  Lemma column_null R l i step :
    column_loan R l 0 1 None -∗ column_loan R l i step None.
  Proof. iIntros "H". iExact "H". Qed.

  Lemma column_order R l order xs :
    column_loan R l 0 1 (Some xs) -∗
    column_loan R l (axis_start order (length xs)) (axis_step order) (Some (fastest order xs)).
  Proof.
    rewrite /column_loan /column_parts. setoid_rewrite (axis_order _ _ order xs). by iIntros "$".
  Qed.

  (* Inline shape and stride arrays alias the length and width fields.
     Every read returns its loan before the next one opens. *)
  Lemma view_columns p base g :
    valid_geometry g ->
    ⊢ column_loan (geometry_fields p base g) (p +ₗ 48) 0 1 (shape g) ∗
      column_loan (geometry_fields p base g) (p +ₗ 56) 0 1 (strides g) ∗
      column_loan (geometry_fields p base g) (p +ₗ 64) 0 1 (suboffsets g).
  Proof.
    intros Hvalid. destruct (supplied_axes _ Hvalid) as (Hshape & Hsteps & Hsub).
    iSplit.
    - iIntros "!> (Hp & Hbuf & Hn & Hsize & Hdim & Hshape & Hsteps & Hsub)".
      iDestruct (inline_column _ _ _ _ Hshape with "Hn Hshape") as (q) "[Hcol Hclose]".
      iExists q. iFrame "Hcol". iIntros "Hcol".
      iDestruct ("Hclose" with "Hcol") as "[Hn Hshape]". by iFrame.
    - iSplit.
      + iIntros "!> (Hp & Hbuf & Hn & Hsize & Hdim & Hshape & Hsteps & Hsub)".
        iDestruct (inline_column _ _ _ _ Hsteps with "Hsize Hsteps") as (q) "[Hcol Hclose]".
        iExists q. iFrame "Hcol". iIntros "Hcol".
        iDestruct ("Hclose" with "Hcol") as "[Hsize Hsteps]". by iFrame.
      + iIntros "!> (Hp & Hbuf & Hn & Hsize & Hdim & Hshape & Hsteps & Hsub)".
        iDestruct (array_column _ _ Hsub with "Hsub") as (q) "[Hcol Hclose]".
        iExists q. iFrame "Hcol". iIntros "Hcol".
        iPoseProof ("Hclose" with "Hcol") as "Hsub". by iFrame.
  Qed.
End Columns.
