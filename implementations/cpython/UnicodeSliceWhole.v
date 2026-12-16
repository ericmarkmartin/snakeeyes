From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells Probe ReferenceWrappers UCS4Widen
  UnicodeJoinGuard UnicodeFromObject.
Require SnakeEyes.CPython.UnicodeSliceCode.

Local Open Scope string_scope.

Definition ul_same_body f :=
  UnicodeSliceCode.impl_unicode_result_unchanged (uf_type f) (uf_exact f)
    (uf_copy f) (uf_retain f).

Section Whole.
  Context `{!refinedcG Σ}.

  (* On an exact object the helper returns another reference to the
     input. A subtype goes straight to the copying helper. *)
  Theorem wp_unicode_result_unchanged api f p exact P (Φ : val -> iProp Σ) :
    fntbl_entry api (ul_same_body f) -∗
    reads_flag P (call_pair (uf_exact f) p (uf_type f)) exact -∗ P -∗
    (P -∗ WP call_ptr (if exact then uf_retain f else uf_copy f) p {{ Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Htest HP Hnext".
    iApply (wp_reference_frame _ _ "unicode" _ p with "Hfn"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha".
    iApply wps_goto; [done|iNext]. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_uj_exact _ _ a with "Htest") as "#Hexact".
    iApply ("Hexact" with "[$Ha $HP]"); first done.
    iIntros (v Hv) "[Ha HP]". iSpecialize ("Hnext" with "HP").
    iApply wps_if; first exact Hv. destruct exact.
    - iApply wps_goto; [done|iNext]. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hr". iApply wps_return.
      iFrame "Hr". by iApply forget_word.
    - iApply wps_goto; [done|iNext]. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hr". iApply wps_return.
      iFrame "Hr". by iApply forget_word.
  Qed.
End Whole.
