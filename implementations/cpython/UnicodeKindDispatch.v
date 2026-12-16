From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell IndexBounds
  UnicodeSized UnicodeSliceInput UnicodeKindFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uk_cases : gmap Z nat :=
  <[1 := 0%nat]> (<[2 := 1%nat]> (<[4 := 2%nat]> ∅)).

Definition uk_targets := [Goto "#3"; Goto "#4"; Goto "#5"].
Definition uk_label (k : Z) :=
  if decide (1 = k) then "#3" else if decide (2 = k) then "#4"
  else if decide (4 = k) then "#5" else "#6".

Lemma uk_cases_valid k i : uk_cases !! k = Some i -> is_Some (uk_targets !! i).
Proof.
  rewrite /uk_cases !lookup_insert lookup_empty.
  repeat case_decide; try discriminate; intros [= <-]; by eexists.
Qed.

Lemma uk_cases_result k :
  default (Goto "#6") (i ← uk_cases !! k; uk_targets !! i) = Goto (uk_label k).
Proof.
  rewrite /uk_cases !lookup_insert lookup_empty /uk_label.
  repeat case_decide; subst; try done; congruence.
Qed.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uk_choice u d n k Φ :=
    if decide (1 = k) then uk_call (uk_one u) d n Φ
    else if decide (2 = k) then uk_call (uk_two u) d n Φ
    else if decide (4 = k) then uk_call (uk_four u) d n Φ
    else (WP text_set (uk_set u) (uk_system u) (uk_bad u) {{ _, Φ (val_of_loc NULL_loc) }})%I.

  Definition uk_route u d n k Φ :=
    if bool_decide (n < 0) then
      (WP text_set (uk_set u) (uk_value u) (uk_negative u) {{ _, Φ (val_of_loc NULL_loc) }})%I
    else uk_choice u d n k Φ.

  Lemma wps_uk_error api exc msg a b c d n Q Φ :
    a ↦|it_layout i32| -∗ pointer_word b d -∗ integer_field c i64 n -∗
    WP text_set api exc msg {{ _, Φ (val_of_loc NULL_loc) }} -∗
    WPs (expr: (text_set api exc msg); Return NULL)%E {{ Q, uk_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hcall". wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iDestruct (forget_integer with "Hc") as "Hc". iDestruct (forget_word with "Hb") as "Hb".
    iApply wps_return. by iFrame.
  Qed.

  Theorem wp_PyUnicode_FromKindAndData api u kv d nv k n Φ :
    val_to_Z kv i32 = Some k -> val_to_Z nv i64 = Some n ->
    fntbl_entry api (uk_body u) -∗ uk_route u d n k Φ -∗
    WP ul_kind_call api kv d nv {{ Φ }}.
  Proof.
    iIntros (Hk Hn) "Hfn Hroute". iApply (wp_uk_frame _ _ _ _ _ _ _ _ Hk Hn with "Hfn").
    iIntros (a b c) "Ha Hb (%Hc & %size & %Hz & Hc)". uk_jump. wps_bind.
    iApply (read_negative_index _ _ _ Hc Hz with "Hc"). iIntros (v Hv) "Hc".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iAssert (integer_field c i64 n) with "[Hc]" as "Hc".
    { iSplit; first done. iExists size. by iFrame. }
    iEval (rewrite /uk_route) in "Hroute". destruct (bool_decide (n < 0)).
    - uk_jump. rewrite /AddrOf. iDestruct (forget_integer with "Ha") as "Ha".
      by iApply (wps_uk_error with "Ha Hb Hc Hroute").
    - uk_jump. uk_jump. wps_bind. iApply (wp_read_integer with "Ha"). iIntros (w Hw) "Ha".
      iDestruct (forget_integer with "Ha") as "Ha".
      iApply (wps_switch _ _ _ _ uk_targets (Goto "#6") uk_cases _ Hw); first apply uk_cases_valid.
      rewrite uk_cases_result /uk_label. iEval (rewrite /uk_choice) in "Hroute".
      destruct (decide (1 = k)); [uk_jump; by iApply (wps_uk_call with "Ha Hb Hc Hroute")|].
      destruct (decide (2 = k)); [uk_jump; by iApply (wps_uk_call with "Ha Hb Hc Hroute")|].
      destruct (decide (4 = k)); [uk_jump; by iApply (wps_uk_call with "Ha Hb Hc Hroute")|].
      uk_jump. rewrite /AddrOf. by iApply (wps_uk_error with "Ha Hb Hc Hroute").
  Qed.
End Dispatch.
