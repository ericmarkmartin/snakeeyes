From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeNewFrame UnicodeNewCode UnicodeClass
  UnicodeThreshold UnicodeSized GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Selection.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition new_error e msg Φ :=
    (WP text_set (nu_setstring e) (nu_system e) msg {{ _, Φ (val_of_loc NULL_loc) }})%I.

  Lemma wps_new_error e f (msg : loc) Φ :
    new_locals f -∗ new_error e msg Φ -∗
    WPs (expr: Call (Val (nu_setstring e)) [@{expr} use{PtrOp} (Val (nu_system e)); &(Val msg)];
      Return NULL) {{ new_blocks e f, new_post f Φ }}.
  Proof.
    iIntros "Hlocals Herror". wps_bind. rewrite /AddrOf.
    iApply (wp_wand with "Herror"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return. by iFrame.
  Qed.

  Definition new_selected e f c n Φ :=
    (nu_max f ↦|it_layout u32| -∗ new_pointers f -∗ new_parameters f c n -∗
      new_sizes f c -∗ WPs Goto "#2" {{ new_blocks e f, new_post f Φ }})%I.

  Definition new_select e f m n Φ :=
    if decide (m > 1114111) then new_error e (nu_bad_maximum e) Φ
    else new_selected e f (storage_for m) n Φ.

  Local Ltac finish_layout :=
    iEval (rewrite /new_select decide_False /storage_for; last lia) in "Hnext";
    iEval (repeat case_decide; try lia) in "Hnext";
    iDestruct (forget_integer with "Hm") as "Hm";
    iApply ("Hnext" with "Hm Hptr [$Hn $Hk $Ha] [$Hh $Hw]").

  Lemma wps_large_layout e f m n Φ :
    65536 ≤ m ->
    integer_field (nu_size f) i64 n -∗ integer_field (nu_max f) u32 m -∗
    nu_kind f ↦|it_layout i32| -∗ nu_width f ↦|it_layout i64| -∗
    integer_field (nu_ascii f) i32 0 -∗ integer_field (nu_header f) i64 56 -∗
    new_pointers f -∗ new_select e f m n Φ -∗
    WPs Goto "#27" {{ new_blocks e f, new_post f Φ }}.
  Proof.
    iIntros (Hm) "Hn Hm Hk Hw Ha Hh Hptr Hnext".
    new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1114111 u32) 1114111); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ m 1114111); [done|done|]. iNext.
    destruct (decide (m > 1114111)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iEval (rewrite /new_select decide_True; last done) in "Hnext".
      new_jump. iApply (wps_new_error with "[-Hnext] Hnext").
      iDestruct (forget_integer with "Hm") as "Hm".
      iDestruct (forget_integer with "Hn") as "Hn".
      iDestruct (forget_integer with "Ha") as "Ha".
      iDestruct (forget_integer with "Hh") as "Hh". by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      new_jump. new_jump.
      iApply (wps_set_width with "Hk Hw"); [done|done|]. iIntros "Hk Hw".
      finish_layout.
  Qed.

  Lemma wps_select_layout e f m n Φ :
    integer_field (nu_size f) i64 n -∗ integer_field (nu_max f) u32 m -∗
    nu_kind f ↦|it_layout i32| -∗ nu_ascii f ↦|it_layout i32| -∗
    new_lengths f -∗ new_pointers f -∗ new_select e f m n Φ -∗
    WPs Goto "#1" {{ new_blocks e f, new_post f Φ }}.
  Proof.
    iIntros "Hn Hm Hk Ha [Hh Hw] Hptr Hnext".
    new_jump. iApply (wps_set_integer _ _ _ 0 with "Ha"); first done. iIntros "Ha".
    iApply (wps_set_cast _ _ _ 56 with "Hh"); [done|done|]. iIntros "Hh".
    iApply (wps_below_literal with "Hm"); [done|done|]. iIntros "Hm".
    destruct (decide (m < 128)).
    - new_jump. iApply (wps_set_width with "Hk Hw"); [done|done|]. iIntros "Hk Hw".
      iDestruct (forget_integer with "Ha") as "Ha". iDestruct (forget_integer with "Hh") as "Hh".
      iApply (wps_set_integer _ _ _ 1 with "Ha"); first done. iIntros "Ha".
      iApply (wps_set_cast _ _ _ 40 with "Hh"); [done|done|]. iIntros "Hh". finish_layout.
    - new_jump. iApply (wps_below_literal with "Hm"); [done|done|]. iIntros "Hm".
      destruct (decide (m < 256)).
      + new_jump. iApply (wps_set_width with "Hk Hw"); [done|done|]. iIntros "Hk Hw". finish_layout.
      + new_jump. iApply (wps_below_literal with "Hm"); [done|done|]. iIntros "Hm".
        destruct (decide (m < 65536)).
        * new_jump. iApply (wps_set_width with "Hk Hw"); [done|done|]. iIntros "Hk Hw". finish_layout.
        * iApply (wps_large_layout with "Hn Hm Hk Hw Ha Hh Hptr Hnext"). lia.
  Qed.
End Selection.
