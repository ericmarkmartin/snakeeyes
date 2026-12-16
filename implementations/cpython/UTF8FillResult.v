From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Stack Memory.
From SnakeEyes.CPython Require Import Fields ASCIIMask UnicodeAllocation MemCopyModel
  UTF8FillCode UTF8FillFrame UTF8FillBuffer UTF8FillCopy UTF8FillInstall UTF8ViewFields.

Local Open Scope Z_scope.

Section Result.
  Context `{!refinedcG Σ}.
  Implicit Types (P : Z -> iProp Σ).

  Definition writer_cleanup e wr (R : iProp Σ) :=
    (WP call_ptr (fe_drop e) wr {{ _, writer_slot wr ∗ R }})%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition fill_services e :=
    (fntbl_entry (fe_bytes e) impl_PyBytes_AS_STRING ∗
      malloc_api token MemDomain (fe_malloc e) ∗ fntbl_entry (fe_copy e) memcpy_body ∗
      cache_setters e)%I.

  (* Deallocation precedes reporting PyMem_Malloc failure. On success
     the two cache fields and all len+1 bytes reach the continuation. *)
  Definition after_writer e h bytes P :=
    ((view_cache h NULL_loc 0 -∗ WP Call (Val (fe_nomem e)) [] {{ _, P (-1) }}) ∧
     (∀ k, view_cache h k (Z.of_nat (length bytes)) -∗ cached_block token k bytes -∗ P 0))%I.

  Definition writer_ready e h wr path bytes P :=
    (view_cache h NULL_loc 0 ∗ writer_payload wr path bytes ∗
      (writer_payload wr path bytes -∗ writer_cleanup e wr (after_writer e h bytes P)))%I.

  (* The width-specific encoder returns an end cursor into its writer.
     Its error path must also leave a writer safe to deallocate. *)
  Definition encoded_output e h wr P v :=
    (unicode_space (writer_cleanup e wr (P (-1)))
      (λ finish, ∃ path bytes,
        ⌜finish = writer_end wr path bytes ∧ Z.of_nat (length bytes) < max_int i64⌝ ∗
        writer_ready e h wr path bytes P)%I v).

  Lemma encoded_output_ready e h wr path bytes P :
    Z.of_nat (length bytes) < max_int i64 ->
    writer_ready e h wr path bytes P -∗
    encoded_output e h wr P (val_of_loc (writer_end wr path bytes)).
  Proof.
    iIntros (Hn) "(Hcache & Hdata & Hdrop)".
    iDestruct (writer_payload_bounds with "Hdata") as "[#Hstart #Hend]".
    iDestruct (loc_in_bounds_has_alloc_id with "Hend") as %[id Hid].
    iRight. iExists (writer_end wr path bytes). iSplit.
    { iPureIntro. split; first done. intros Heq. by rewrite Heq in Hid. }
    iSplitR; first by iApply wp_if_precond_alloc.
    iExists path, bytes. iSplit; first done. rewrite /writer_ready. by iFrame.
  Qed.
End Result.
