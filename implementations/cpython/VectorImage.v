From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeFraming NativeFrozen NativeSlices.
From SnakeEyes.CPython Require Import GCHeader Probe SequenceCheck VectorCallCode
  VectorFields VectorFunction.

Local Open Scope Z_scope.

(* The type and flags are always read. An instance needs a vectorcall
   word only on the enabled branch, even when that word is NULL. *)
Definition inline_words p t flags off vf vo target : list (loc * val) :=
  (p +ₗ 8, val_of_loc t) :: (t +ₗ 168, vf) ::
  if feature flags vector_bit then
    [(t +ₗ 56, vo); (vector_field p off, val_of_loc (pointer target))]
  else [].

Definition vector_image h p target t flags off vf vo :=
  heap_state_loc_in_bounds p 16 h ∧ heap_state_loc_in_bounds t 416 h ∧
  has_layout_loc (p +ₗ 8) void* ∧
  has_layout_loc (t +ₗ 168) (it_layout u64) ∧ val_to_Z vf u64 = Some flags ∧
  (if feature flags vector_bit then
     0 < off ∧ has_layout_loc (t +ₗ 56) (it_layout i64) ∧ val_to_Z vo i64 = Some off
   else target = None) ∧ heap_slices h (inline_words p t flags off vf vo target).

Lemma vector_image_grows h k p target t flags off vf vo :
  extends_heap h k -> vector_image h p target t flags off vf vo ->
  vector_image k p target t flags off vf vo.
Proof.
  intros (Hmap & Hal & _) (Hp & Ht & Hpl & Hfl & Hv & Hoffset & Hcells).
  have Hb : ∀ l n, heap_state_loc_in_bounds l n h -> heap_state_loc_in_bounds l n k.
  { intros l n (i & al & Hi & Ha & Hbounds). exists i,al. split; first done.
    split; last done. by eapply lookup_weaken. }
  split; first by apply Hb. split; first by apply Hb. do 4 (split; first done).
  exact (slices_grow _ _ _ Hmap Hal Hcells).
Qed.

Section Image.
  Context `{!refinedcG Σ}.

  Definition vector_cells p target t flags off vf vo :=
    vector_storage p target (VectorInfo t flags off 1) (type_word p t) 1 vf 1 vo.

  Theorem lend_vector h p target t flags off vf vo :
    vector_image h p target t flags off vf vo ->
    frozen_cells h -∗ vector_cells p target t flags off vf vo ∗
      (vector_cells p target t flags off vf vo -∗ frozen_cells h).
  Proof.
    iIntros ((Hp & Ht & Hpl & Hfl & Hv & Hoffset & Hcells)) "H".
    iDestruct (frozen_bound _ _ _ Hp with "H") as "#Hp".
    iDestruct (frozen_bound _ _ _ Ht with "H") as "#Ht".
    iDestruct (lend_slices _ _ Hcells with "H") as "[Hwords Hclose]".
    rewrite /vector_cells /vector_storage /=.
    iEval (rewrite /slice_cells /inline_words !big_sepL_cons /=) in "Hwords".
    iDestruct "Hwords" as "(Hobj & Hflags & Hextra)".
    destruct (feature flags vector_bit) eqn:Hbit.
    - destruct Hoffset as (Hpos & Hol & Ho).
      iDestruct "Hextra" as "(Hoff & Hslot & _)".
      iSplitL "Hobj Hflags Hoff Hslot".
      + iSplitL "Hobj"; [by iFrame "Hp Hobj"|].
        iSplitL "Hflags"; [by iFrame "Ht Hflags"|]. iSplit; first done.
        iSplitL "Hoff"; [by iFrame "Ht Hoff"|done].
      + iIntros "((_ & _ & Hobj) & (_ & _ & _ & Hflags) & _ & (_ & _ & _ & Hoff) & Hslot)".
        iApply "Hclose". rewrite /slice_cells /inline_words Hbit !big_sepL_cons /=. by iFrame.
    - iSplitL "Hobj Hflags".
      + iSplitL "Hobj"; [by iFrame "Hp Hobj"|].
        iSplitL "Hflags"; [by iFrame "Ht Hflags"|done].
      + iIntros "((_ & _ & Hobj) & (_ & _ & _ & Hflags) & _)".
        iApply "Hclose". rewrite /slice_cells /inline_words Hbit !big_sepL_cons /=. by iFrame.
  Qed.
End Image.
