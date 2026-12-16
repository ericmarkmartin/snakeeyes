From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Widen
  UTF8ViewCode UTF8ViewFields UTF8FillFrame UTF8FillCopy.

Local Open Scope Z_scope.

Definition set_cache_length e f :=
  Call (Val (fe_set_length e))
    [use{PtrOp} (Val (ff_string f)); use{IntOp i64} (Val (ff_len f))]%E.

Definition set_cache_pointer e f :=
  Call (Val (fe_set e)) [use{PtrOp} (Val (ff_string f)); use{PtrOp} (Val (ff_cache f))]%E.

Section Install.
  Context `{!refinedcG Σ}.

  Definition cache_setters e :=
    (fntbl_entry (fe_set_length e) impl_PyUnicode_SET_UTF8_LENGTH ∗
      fntbl_entry (fe_set e) impl_PyUnicode_SET_UTF8)%I.

  (* The pointer is the final metadata write. On this GIL path
     neither field update can invoke an encoder or release the writer. *)
  Lemma wps_cache_install e f h k d n s Q Φ :
    cache_setters e -∗ pointer_word (ff_string f) h -∗ copy_cells f k d n -∗
    view_cache h NULL_loc 0 -∗
    (ff_string f ↦|void*| -∗ fill_start_space f -∗ view_cache h k (Z.of_nat n) -∗
      WPs s {{ Q, Φ }}) -∗
    WPs (expr: (set_cache_length e f); expr: (set_cache_pointer e f); s) {{ Q, Φ }}.
  Proof.
    iIntros "[Hlength Hpointer] Ha (Hk & Hd & Hn) (#Hb & Hlen & Hptr) Hnext".
    iDestruct (forget_integer with "Hlen") as "Hlen".
    iDestruct (forget_word with "Hptr") as "Hptr".
    wps_bind. rewrite /set_cache_length. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iPoseProof (wp_PyUnicode_SET_UTF8_LENGTH _ _ _ _ Hv with "Hlength Hb Hlen") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[_ Hlen]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. rewrite /set_cache_pointer. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hk"). iIntros "Hk".
    iPoseProof (wp_PyUnicode_SET_UTF8 with "Hpointer Hb Hptr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[_ Hptr]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iDestruct (forget_word with "Ha") as "Ha".
    iDestruct (forget_word with "Hk") as "Hk".
    iDestruct (forget_word with "Hd") as "Hd".
    iDestruct (forget_integer with "Hn") as "Hn".
    iApply ("Hnext" with "Ha [$Hk $Hd $Hn] [Hlen Hptr]"). by iFrame "∗ Hb".
  Qed.
End Install.
