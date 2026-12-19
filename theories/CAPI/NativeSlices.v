From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeCells NativeLend NativeFraming NativeFrozen.

(* Each field is checked on the fragment that remains after lending
   the earlier fields. This works for disjoint offsets in one object,
   or for cells in unrelated allocations. *)
Fixpoint heap_slices (h : heap_state) (fields : list (loc * val)) : Prop :=
  match fields with
  | [] => True
  | (l,v) :: rest =>
    heap_state_loc_in_bounds l (length v) h ∧ stack_bytes l v 0 h.(hs_heap) ∧
    heap_slices (cut_frozen h l v) rest
  end.

Lemma cut_bytes_mono a n (h t : heap) :
  h ⊆ t -> cut_bytes a n h ⊆ cut_bytes a n t.
Proof.
  revert a h t. induction n as [|k IH]; intros a h t Hsub; first done.
  cbn [cut_bytes]. apply IH. by apply delete_mono.
Qed.

Lemma slices_grow h t fields :
  h.(hs_heap) ⊆ t.(hs_heap) -> h.(hs_allocs) ⊆ t.(hs_allocs) ->
  heap_slices h fields -> heap_slices t fields.
Proof.
  revert h t. induction fields as [|[l v] fields IH]; first done.
  intros h t Hsub Halloc [(i & al & Hl & Hi & Hb) [Hbytes Hrest]].
  split; [|split].
  - exists i,al. split; first done. split; last done. by eapply lookup_weaken.
  - by eapply kept_bytes.
  - exact (IH (cut_frozen h l v) (cut_frozen t l v) (cut_bytes_mono l.2 (length v) _ _ Hsub) Halloc Hrest).
Qed.

Section Loans.
  Context `{!heapG Σ}.

  Definition slice_cells (fields : list (loc * val)) : iProp Σ :=
    ([∗ list] field ∈ fields, field.1 ↦ field.2)%I.

  Lemma lend_slices h fields :
    heap_slices h fields ->
    frozen_cells h -∗ slice_cells fields ∗ (slice_cells fields -∗ frozen_cells h).
  Proof.
    revert h. induction fields as [|[l v] fields IH]; intros h.
    - rewrite /slice_cells big_sepL_nil. iIntros (_) "H". iSplit; first done. by iIntros "_".
    - iIntros ((Hbounds & Hbytes & Hrest)) "H".
      iDestruct (frozen_take _ _ _ Hbounds Hbytes with "H") as "(Hl & H & Hback)".
      iDestruct (IH _ Hrest with "H") as "[Hmore Hclose]".
      rewrite /slice_cells big_sepL_cons /=. iFrame "Hl Hmore".
      iIntros "[Hl Hmore]". iApply ("Hback" with "Hl"). by iApply "Hclose".
  Qed.
End Loans.
