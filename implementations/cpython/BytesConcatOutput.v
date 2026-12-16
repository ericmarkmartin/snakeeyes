From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen ASCIIMask BufferStorage
  MemCopyModel UTF8FillCode UTF8FillBuffer ByteArrayConcatFrame ByteArrayConcatRelease
  ByteArrayConcatDone ByteArrayConcatSpan ConcatCopy BytesConcatFrame BytesConcatPair
  BytesConcatDone.

Local Open Scope string_scope.

Definition bc_dest e (a : loc) :=
  Call (Val (bc_start e)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E].

Section Output.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ) (Q : iProp Σ).

  Lemma read_bc_dest e a p :
    fntbl_entry (bc_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    reads_ptr (pointer_word a p) (bc_dest e a) (p +ₗ 32).
  Proof.
    iIntros "#Hfn #Hb !>" (Φ) "Ha Hnext".
    rewrite /bc_dest. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyBytes_AS_STRING with "Hfn Hb") as "Hdo".
    iApply (wp_wand with "Hdo"). iIntros (r ->). by iApply "Hnext".
  Qed.

  (* Even empty spans must have valid addresses for memcpy. Neither
     copy includes the trailing NUL initialized by the constructor. *)
  Definition bc_fill e s p n m Q :=
    (∃ first second xs ys, ⌜length xs = n ∧ length ys = m⌝ ∗
       fntbl_entry (bc_start e) impl_PyBytes_AS_STRING ∗
       fntbl_entry (ac_copy (bc_buffers e)) memcpy_body ∗
       ac_span (ac_va s) first xs ∗ ac_span (ac_vb s) second ys ∗
       ((p +ₗ 32) ↦ scan_bytes (xs ++ ys) -∗ ac_span (ac_va s) first xs -∗
         ac_span (ac_vb s) second ys -∗ ac_done (bc_buffers e) s Q))%I.

  Definition bc_space e s n m Φ v :=
    (⌜v = val_of_loc NULL_loc⌝ ∗ ac_done (bc_buffers e) s (Φ v) ∨
     ∃ p, ⌜v = val_of_loc p⌝ ∗ loc_in_bounds p 40 ∗ byte_block (p +ₗ 32) (n + m) ∗
       bc_fill e s p n m (Φ v))%I.

  Lemma wps_bc_output e s p n m Φ :
    ac_a s ↦|void*| -∗ ac_b s ↦|void*| -∗ pointer_word (ac_result s) p -∗
    loc_in_bounds p 40 -∗ byte_block (p +ₗ 32) (n + m) -∗
    bc_fill e s p n m (Φ (val_of_loc p)) -∗
    WPs Goto "#12" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd #Hbound Hblock Hfill".
    iDestruct "Hfill" as (first second xs ys [<- <-]) "(Hstart & Hcopy & Hleft & Hright & Hfinish)".
    iEval (rewrite -length_app) in "Hblock".
    iPoseProof (read_bc_dest _ (ac_result s) p with "Hstart Hbound") as "#Hdest".
    bc_copy_jump.
    iApply (wps_concat_copies with "Hcopy Hdest Hd Hblock Hleft Hright").
    iIntros "[%Hd Hd] Hbytes Hleft Hright". bc_copy_jump.
    iApply (wps_bc_done _ _ (val_of_loc p) with "[Ha Hb Hd] (Hfinish Hbytes Hleft Hright)").
    iFrame. iPureIntro. split; first done. by rewrite val_to_of_loc.
  Qed.
End Output.
