From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory StringBuffers.
From SnakeEyes.CPython Require Import ByteArrayView ByteArrayViewApi ByteArrayViewRow
  ByteArrayNewRow ByteArrayCopyLoan.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Definition cleared_array (bs : list byte) := match bs with [] => [] | _ :: rest => byte0 :: rest end.

Section Access.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_read_copied client api get empty size p q bs :
    (q ≤ 1)%Qp ->
    fntbl_entry client (impl_client_first api) -∗ bytearray_entries api get empty size -∗
    empty ↦{q} [zero_byte] -∗ copied_array token p bs -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 (byte_val <$> bs))⌝ ∗
      empty ↦{q} [zero_byte] ∗ copied_array token p bs }}.
  Proof.
    iIntros (Hq) "Hclient Hview Hempty Hrow".
    destruct bs as [|b bs].
    - iDestruct "Hrow" as "(%base & [Hsize Hrest] & Hbuffer)".
      iPoseProof (wp_first_physical client api get empty size p 1 empty q [] Hq
        with "Hclient Hview [Hsize] Hempty") as "Hcall".
      { iFrame "Hsize". done. }
      iApply (wp_wand with "Hcall"). iIntros (v) "($ & [Hsize _] & $)".
      iExists base. by iFrame.
    - iDestruct (borrow_copied _ p empty (b :: bs) ltac:(discriminate) with "Hrow")
        as (k) "(Hfields & Hdata & Hclose)".
      iPoseProof (wp_first_physical _ _ _ _ _ _ _ _ 1 _ ltac:(done)
        with "Hclient Hview Hfields Hdata") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "($ & Hfields & Hdata)".
      iFrame "Hempty". by iApply ("Hclose" with "[] Hfields Hdata").
  Qed.

  Theorem wp_zero_copied client api get empty size p b bs :
    fntbl_entry client (impl_client_zero_first api) -∗ bytearray_entries api get empty size -∗
    copied_array token p (b :: bs) -∗
    WP call_ptr client p {{ _, copied_array token p (byte0 :: bs) }}.
  Proof.
    iIntros "Hclient Hview Hrow".
    iDestruct (borrow_copied _ p empty (b :: bs) ltac:(discriminate) with "Hrow")
      as (k) "(Hfields & Hdata & Hclose)".
    iPoseProof (wp_zero_first_physical with "Hclient Hview Hfields Hdata") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hfields Hdata]".
    by iApply ("Hclose" with "[] Hfields Hdata").
  Qed.
End Access.
