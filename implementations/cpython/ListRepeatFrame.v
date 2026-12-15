From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe MemoryLimit Payload ListCells ListRepeatSlot IndexedFrame ListRepeatCode ListRepeatChecks
  ReserveCells ContainerCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record repetition_frame := RepetitionFrame {
  rr_self : loc; rr_count : loc; rr_output : loc; rr_items : loc; rr_index : loc; rr_input : loc
}.

Definition repetition_locals f := [rr_output f; rr_items f; rr_index f; rr_input f].
Definition repetition_blocks l f :=
  indexed_blocks (locked_repeat l) "self" "n" (rr_self f) (rr_count f) (repetition_locals f).

Ltac repetition_jump :=
  iApply wps_goto; [rewrite /repetition_blocks /indexed_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition repetition_start f p len n :=
    (pointer_word (rr_self f) p ∗ number (rr_count f) n ∗ number (rr_input f) len ∗
     rr_output f ↦|it_layout i64| ∗ rr_items f ↦|void*| ∗ rr_index f ↦|it_layout i64|)%I.

  Definition repetition_post l f p Φ :=
    indexed_post (locked_repeat l) (rr_self f) (rr_count f) (repetition_locals f)
      (repeat_status l p Φ).

  Lemma repetition_close l f p len n Φ v :
    repetition_start f p len n -∗ repeat_status l p Φ v -∗ repetition_post l f p Φ v.
  Proof.
    iIntros "(Ha & Hb & Hi & Ho & Hit & Hj) Hret".
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (number_layout with "Hb") as "Hb". iPoseProof (number_layout with "Hi") as "Hi".
    rewrite /repetition_post /indexed_post /indexed_locals /repetition_locals /=. by iFrame.
  Qed.

  Definition repeat_checks l size :=
    (fntbl_entry (rl_locked l) (locked_repeat l) ∗ fntbl_entry size impl_Py_SIZE ∗
      fntbl_entry (rl_size l) (impl_PyList_GET_SIZE size))%I.

  Lemma wp_repeat_start l size p iv len n Φ :
    val_to_Z iv i64 = Some n -> repeat_checks l size -∗ list_size_cell p len -∗
    (∀ f, list_size_cell p len -∗ repetition_start f p len n -∗
      WPs (if{IntOp i32, Some "#1"}: repeat_unchanged (rr_input f) (rr_count f)
        then Goto "#14" else Goto "#15") {{ repetition_blocks l f, repetition_post l f p Φ }}) -∗
    WP call_index (rl_locked l) p iv {{ repeat_status l p Φ }}.
  Proof.
    iIntros (Hi) "(Hapi & Hsize & Hcache) Hn Hnext".
    iApply (wp_indexed_frame (locked_repeat l) "self" "n" _ _ _ _ _ eq_refl eq_refl Hi
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|items [|j [|input [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Ho & Hit & Hj & Hin & _)".
    iPoseProof (read_list_size _ p len with "Hsize") as "#Hget".
    iPoseProof (read_cached_from "list" with "Hget Hcache") as "#Hcached"; first discriminate.
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hcached") as "#Hread".
    indexed_jump. wps_bind. iApply ("Hread" with "[$Ha $Hn]"). iIntros (v Hv) "[Ha Hn]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hin"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hin) "Hin".
    iApply ("Hnext" $! (RepetitionFrame a b out items j input) with "Hn").
    iFrame "Ho Hit Hj". iSplitL "Ha"; first by iFrame.
    iSplitL "Hb"; [iExists iv|iExists v]; by iFrame.
  Qed.
End Frame.
