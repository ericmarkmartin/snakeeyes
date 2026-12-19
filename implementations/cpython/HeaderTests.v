From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SizeDispatch Headers TruthDispatch FieldValidity
  ProtocolCode Probe TypeChecks ObjectTypeShare.

Section HeaderTests.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable h : object_heap Id.
  Local Notation cells := (class_cells ptr h).

  Lemma class_cell_valid x :
    live h x -> ⊢ valid_pointer cells (ptr x).
  Proof.
    intros [d Hx].
    iApply (valid_inside cells (object_type (ptr x) (ptr (class_id d))));
      last iApply ptr_field_valid.
    iIntros "!> Hheaders".
    by iDestruct (big_sepM_lookup _ _ _ _ Hx with "Hheaders") as "$".
  Qed.

  (* The argument can alias the target type object. Split its read
     fraction so all live headers remain available for comparison. *)
  Lemma class_is_type api getter x d target :
    heap_closed h -> object_at h x d -> live h target ->
    fntbl_entry getter impl_Py_TYPE -∗ fntbl_entry api (impl_Py_IS_TYPE getter) -∗
    reads_flag cells (call_pair api (ptr x) (ptr target))
      (same_type (ptr (class_id d)) (ptr target)).
  Proof.
    iIntros (Hclosed Hx Htarget) "Hget Hapi".
    iPoseProof (class_cell_valid _ (live_class _ _ (class_of_live h x d Hclosed Hx))) as "#Ht".
    iPoseProof (class_cell_valid _ Htarget) as "#Htarget".
    iPoseProof (read_Py_IS_TYPE api getter (ptr x) _ _ cells with "Ht Htarget Hget Hapi") as "#Hread".
    iApply (flag_access with "[] Hread"). iIntros "!> Hheaders".
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hx with "Hheaders") as "[Hobj Hback]".
    iDestruct (share_object_type with "Hobj") as "[Hleft Hright]".
    iSplitL; first by iFrame "Hleft"; iApply "Hback".
    by iIntros "[_ $]".
  Qed.
End HeaderTests.
