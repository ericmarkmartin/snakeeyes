From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen UCS4Allocate UCS4Start
  DiagnosticCall UnicodeJoinFrame UnicodeAppendGuard UnicodeResizeGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ur_bad_call e line := internal_error (ur_bad e) (ur_file e) (i2v line i32).
Definition ur_fail := UnOp NegOp (IntOp i32) (i2v 1 i32).
Definition ur_local_call (api a b : loc) :=
  (Call (Val api) [@{expr} use{PtrOp} (Val a); use{IntOp i64} (Val b)])%E.

Section Entry.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Φ : val -> iProp Σ).

  Definition ur_call api p n Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ WP call_index api p v {{ Φ }})%I.

  Definition ur_request e pv n Φ :=
    (if bool_decide (pv = NULL_loc)
     then WP ur_bad_call e 1907 {{ _, Φ (i2v (-1) i32) }}
     else ∃ p P ok,
       pointer_word pv p ∗ ur_checked (ur_common e) p P ok ∗ P ∗
       (pointer_word pv p -∗ P -∗
         if ur_rejected p ok n then WP ur_bad_call e 1913 {{ _, Φ (i2v (-1) i32) }}
         else ur_call (ur_worker e) pv n Φ))%I.

  Lemma wp_ur_local_call api a b p n Φ (Ψ : val -> iProp Σ) :
    pointer_word a p -∗ integer_field b i64 n -∗ ur_call api p n Φ -∗
    (∀ v, pointer_word a p -∗ integer_field b i64 n -∗ Φ v -∗ Ψ v) -∗
    WP ur_local_call api a b {{ Ψ }}.
  Proof.
    iIntros "Ha Hb Hcall Hnext". rewrite /ur_local_call.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_read_integer with "Hb"). iIntros (nv Hnv) "Hb".
    iApply (wp_wand with "(Hcall [])"); first done.
    iIntros (v) "Hout". by iApply ("Hnext" with "Ha Hb Hout").
  Qed.

  Lemma wps_ur_fail blocks Φ :
    Φ (i2v (-1) i32) -∗ WPs Return ur_fail {{ blocks, Φ }}.
  Proof.
    iIntros "Hout". wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    by iApply wps_return.
  Qed.

  Lemma wps_ur_bad e line blocks Φ R :
    WP ur_bad_call e line {{ _, R }} -∗ (R -∗ Φ (i2v (-1) i32)) -∗
    WPs (expr: ur_bad_call e line; Return ur_fail) {{ blocks, Φ }}.
  Proof.
    iIntros "Hcall Hnext". wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_ur_fail. by iApply "Hnext".
  Qed.

  Theorem wp_PyUnicode_Resize api e pv nv n Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (ur_body e) -∗ ur_request e pv n Φ -∗ WP call_index api pv nv {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn Hreq".
    iApply (wp_indexed_frame (ur_body e) "p_unicode" "length" _ _ _ _
      _ eq_refl eq_refl Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|? ?]]; try discriminate.
    rewrite /indexed_locals /=. iDestruct "Hlocals" as "[Hc _]".
    iAssert (pointer_word a pv) with "[$Ha]" as "Ha"; first done.
    iAssert (integer_field b i64 n) with "[Hb]" as "Hb".
    { iSplit; first done. iExists nv. by iFrame. }
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Ha"). iIntros "Ha". rewrite /ur_request. case_bool_decide as Hnull.
    - subst pv. iApply (wp_null_value_left _ _ (val_to_of_loc NULL_loc)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
      iApply (wps_ur_bad with "Hreq"). iIntros "Hout".
      iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_integer with "Hb") as "Hb".
      by iFrame.
    - iDestruct "Hreq" as "(%p & %P & %ok & Hslot & Hchecked & HP & Hnext)".
      iAssert (loc_in_bounds pv 0) as "#Hnz".
      { iDestruct "Hslot" as "[_ Hslot]". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wp_test_nonnull with "Hnz"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. indexed_jump. wps_bind. wp_bind.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (read_cursor with "Hslot"). iIntros "Hslot".
      iApply (wps_set_word with "Hc"). iIntros "Hc". wps_bind.
      iApply (read_ur_invalid _ c b with "Hchecked [$Hc $Hb $HP]").
      iIntros (v Hv) "(Hc & Hb & HP)". iSpecialize ("Hnext" with "Hslot HP").
      iDestruct (forget_word with "Hc") as "Hc". destruct (ur_rejected p ok n).
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
        iApply (wps_ur_bad with "Hnext"). iIntros "Hout".
        iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_integer with "Hb") as "Hb".
        by iFrame.
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
        wps_bind. iApply (wp_ur_local_call with "Ha Hb Hnext").
        iIntros (r) "Ha Hb Hout". iApply wps_return.
        iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_integer with "Hb") as "Hb".
        by iFrame.
  Qed.
End Entry.
