From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells Payload.

Section PayloadCall.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* A getter that receives a local pointer after an implicit void *
     conversion may return either a field or an address inside a record. *)
  Lemma read_payload_call a p api k P :
    has_layout_loc a void* ->
    reads_ptr P (call_ptr api p) k -∗
    reads_ptr (a ↦ val_of_loc p ∗ P) (size_call_expr api a) k.
  Proof.
    intros Ha. iIntros "#Hget !>" (Φ) "[Ha HP] Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Hget" with "HP"). iIntros "HP". by iApply ("Hnext" with "[$Ha $HP]").
  Qed.

  Lemma read_payload_word a p api k P :
    reads_ptr P (call_ptr api p) k -∗
    reads_ptr (pointer_word a p ∗ P) (size_call_expr api a) k.
  Proof.
    iIntros "#Hget !>" (Φ) "[[%Ha Ha] HP] Hnext".
    iPoseProof (read_payload_call _ _ _ _ _ Ha with "Hget") as "#Hcall".
    iApply ("Hcall" with "[$Ha $HP]"). iIntros "[Ha HP]".
    by iApply ("Hnext" with "[$Ha $HP]").
  Qed.
End PayloadCall.
