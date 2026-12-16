From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen
  Thread ReferenceWrappers BytesNewRow BytesReallocFrame BytesReallocGuard BytesReallocRequest.

Local Open Scope string_scope.

Section Call.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Casting a void pointer retains its representation in Caesium.
     A successful object allocation has a canonical address. A NULL
     result can also be represented by an all-zero integer. *)
  Definition br_reply e s pv n p old Φ (r : val) :=
    (∃ q, ⌜val_to_loc r = Some q⌝ ∗
      if bool_decide (q = NULL_loc) then
        ⌜has_layout_loc pv void*⌝ -∗ pv ↦ r -∗ WP call_ptr (br_free e) p {{ _, br_nomem e Φ }}
      else loc_in_bounds q 0 ∗ (pointer_word pv q -∗ br_saved s pv (Z.of_nat n) p old -∗
        WPs Goto "#11" {{ br_blocks e s, br_post s Φ }}))%I.

  Definition br_request e s pv n p old Φ :=
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat (bytes_extent n))⌝ -∗
      WP call_index (br_realloc e) p v {{ br_reply e s pv n p old Φ }})%I.

  Lemma wps_br_realloc e s pv n p old Φ :
    br_saved s pv (Z.of_nat n) p old -∗ pv ↦|void*| -∗
    br_request e s pv n p old Φ -∗
    WPs Goto "#8" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "([Ha Hb] & Hv & Ho & Ht) Hp Halloc".
    br_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hv"). iIntros "Hv".
    iApply (wp_br_amount with "Hb"). iIntros (z Hz) "Hb".
    iApply (wp_wand with "(Halloc [])"); first done.
    iIntros (r) "(%q & %Hr & Hreply)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext. wps_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first exact (val_to_loc_length r (ex_intro _ _ Hr)).
    iIntros (Hp) "Hp". wps_bind. iApply wp_left_operand. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_reference_load _ _ _ _ Hp Hr with "Hp"). iIntros "Hp".
    iAssert (br_saved s pv (Z.of_nat n) p old) with "[Ha Hb Hv Ho Ht]" as "Hs".
    { by iFrame. }
    case_bool_decide as Hnull.
    - subst q. iApply (wp_is_null _ _ Hr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_br_free with "Hs (Hreply [] Hp)").
    - destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iDestruct "Hreply" as "[#Hbound Hnext]".
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "[$Hp] Hs").
  Qed.
End Call.
