From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells Increment CountWord ByteArrayConcatGet
  BytesConcatFrame BytesConcatGuard BytesConcatDispatch BytesAppendFrame BytesAppendError.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.

Section Acquire.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  Definition ip_visit e s pv q Φ :=
    ac_acquire (bc_buffers e) q (bc_view s)
      (ip_waiting s pv -∗ WPs Goto "#22" {{ bc_blocks e s, bc_post s Φ }})%I
      (ip_rejected e (bc_view s) pv q Φ).

  (* Only an exact bytes object with a count of one enters this branch.
     The right export is a full call and can change both the left object
     and the slot. No saved uniqueness fact survives that call here. *)
  Lemma wp_ip_visit api e pv p q R Φ :
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_exact_read e p R true -∗ pointer_word pv p -∗ loc_in_bounds q 0 -∗
    low_count p 1 -∗ upper_half p -∗ R -∗
    (∀ s, pointer_word pv p -∗ low_count p 1 -∗ upper_half p -∗ R -∗
      view_space (bc_view s) -∗ ip_visit e s pv q Φ) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hcount #Htype Hp Hq Hlo Hhi HR Hvisit".
    iApply (wp_bc_dispatch _ _ _ _ _ 1 _ true with "Hfn Hcount [] Hp Hq Hlo Hhi HR").
    { by iIntros "!> _". }
    iIntros (s) "Hlo Hhi HR Ha Hb Hs Hp".
    iDestruct (ip_open with "Hs") as "(Htemps & Hold & Hview)".
    iPoseProof ("Hvisit" $! s with "Hp Hlo Hhi HR Hview") as "Hget".
    rewrite bool_decide_eq_true_2; last done. bc_jump. wps_bind.
    iApply (wp_ac_failed with "Hb Hget"). iIntros (failed) "Hb Hnext".
    iApply wps_if; first apply i2v_bool_Some.
    destruct failed.
    - by iApply (wps_ip_rejected with "Ha Hb Htemps Hold Hnext").
    - iPoseProof (forget_word with "Hb") as "Hb".
      by iApply ("Hnext" with "[$Ha $Hb $Htemps $Hold]").
  Qed.
End Acquire.
