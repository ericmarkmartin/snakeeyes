From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields UTF8FillCode UTF8FillBuffer.

Definition bytes_address_call (api : loc) (arg : expr) :=
  Call (Val api) [@{expr} UnOp (CastOp PtrOp) PtrOp arg].

Section Address.
  Context `{!refinedcG Σ}.

  (* Both a saved local and a caller-owned pointer slot can supply the
     argument. In particular a resize can change the pointer in a slot. *)
  Lemma read_bytes_address api arg (P : iProp Σ) p :
    fntbl_entry api impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    reads_ptr P arg p -∗ reads_ptr P (bytes_address_call api arg) (p +ₗ 32).
  Proof.
    iIntros "#Hfn #Hb #Hread !>" (Φ) "HP Hnext".
    rewrite /bytes_address_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "HP"). iIntros "HP".
    iPoseProof (wp_PyBytes_AS_STRING with "Hfn Hb") as "Hdo".
    iApply (wp_wand with "Hdo"). iIntros (r ->). by iApply "Hnext".
  Qed.
End Address.
