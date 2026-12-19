From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare MemCompareModel MemCompareUnits.

Section Entry.
  Context `{!refinedcG Σ}.

  (* One concrete implementation of the sign-only contract. The
     zero-length path does not read either address. *)
  Theorem wp_memcmp api :
    fntbl_entry api memcmp_body -∗ mem_compare api.
  Proof.
    iIntros "#Hentry !>" (p q nv α β xs ys Hlen Hn) "Hx Hy".
    rewrite -!cmp_bytes_packed /byte_order.
    iApply (wp_compare_elements api u8 cmp_octet byte_val p q nv α β xs ys
      ltac:(by apply has_layout_loc_1) ltac:(by apply has_layout_loc_1)
      (cmp_bytes_fits xs) (cmp_bytes_fits ys) Hlen Hn with "Hentry Hx Hy").
  Qed.
End Entry.
