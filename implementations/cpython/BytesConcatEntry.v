From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Allocate UCS4Widen
  BytesConcatFrame BytesConcatClear.

Local Open Scope string_scope.

Section Entry.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Theorem wp_bc_null_left api e pv q Φ :
    fntbl_entry api (bc_body e) -∗ pointer_word pv NULL_loc -∗
    (pointer_word pv NULL_loc -∗ Φ VOID) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hp Hnext". iApply (wp_bc_frame with "Hfn"). iIntros (s) "Ha Hb Hs".
    bc_jump. wps_bind. iApply wp_left_operand. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wp_null_value_left _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. bc_jump. iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hb") as "Hb".
    iFrame. by iApply "Hnext".
  Qed.

  Lemma wp_bc_left api e pv p q Φ :
    fntbl_entry api (bc_body e) -∗ pointer_word pv p -∗ loc_in_bounds p 0 -∗
    (∀ s, pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗ bc_locals s -∗
      pointer_word pv p -∗ WPs Goto "#1" {{ bc_blocks e s, bc_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hp #Hbound Hnext". iApply (wp_bc_frame with "Hfn"). iIntros (s) "Ha Hb Hs".
    bc_jump. wps_bind. iApply wp_left_operand. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wp_test_nonnull with "Hbound").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. bc_jump.
    by iApply ("Hnext" with "Ha Hb Hs Hp").
  Qed.

  Theorem wp_bc_null_right api e pv p Φ :
    fntbl_entry api (bc_body e) -∗ pointer_word pv p -∗ loc_in_bounds p 0 -∗
    (pointer_word pv NULL_loc -∗ WP call_ptr (bc_dec e) p {{ _, Φ VOID }}) -∗
    WP call_pair api pv NULL_loc {{ Φ }}.
  Proof.
    iIntros "Hfn Hp #Hbound Hnext". iApply (wp_bc_left with "Hfn Hp Hbound").
    iIntros (s) "Ha Hb Hs Hp". bc_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_null_value_left _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. bc_jump.
    iPoseProof (forget_word with "Hb") as "Hb".
    iApply (wps_bc_clear _ _ BCNoRight with "Ha Hb Hs Hp").
    iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[? Halloc].
    rewrite /bc_clear bool_decide_false; first by iFrame "Hbound Hnext".
    intros ->. discriminate.
  Qed.

  Lemma wp_bc_present api e pv p q Φ :
    fntbl_entry api (bc_body e) -∗ pointer_word pv p -∗
    loc_in_bounds p 0 -∗ loc_in_bounds q 0 -∗
    (∀ s, pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗ bc_locals s -∗
      pointer_word pv p -∗ WPs Goto "#2" {{ bc_blocks e s, bc_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hp #Hbound #Hq Hnext". iApply (wp_bc_left with "Hfn Hp Hbound").
    iIntros (s) "Ha Hb Hs Hp". bc_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Hq").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. bc_jump.
    by iApply ("Hnext" with "Ha Hb Hs Hp").
  Qed.
End Entry.
