From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import CompareIdentity RichFrame RichModel RichTypes RichAttempt
  RichBoolean RichError RichDispatchCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition rd_cases : gmap Z nat := <[2 := 0%nat]> (<[3 := 1%nat]> ∅).
Definition rd_targets := [Goto "#5"; Goto "#6"].

Section Fallback.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Variable t : loc.

  Definition rd_defaults : iProp Σ :=
    (compare_identity model runtime receiver ∗ rd_retain_spec model runtime owned env ∗
      rd_error_spec env model runtime receiver t)%I.

  Lemma wps_rd_fallback f p q i op seen x y w :
    rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    fntbl_entry (rd_type env) impl_Py_TYPE -∗ rd_defaults -∗
    rd_idle f t p q i seen -∗ rd_pair runtime receiver p q x y w -∗
    WPs Goto "#3" {{ rd_blocks env f,
      rd_post f (rd_answer runtime receiver owned p q x y (rd_run model op x y [] w)) }}.
  Proof.
    iIntros (Hl Hi) "#Htype (#Hid & #Hretain & #Herror) ((Ht & Ha & Hb & Ho) & Hrest) HP".
    have [_ [_ [_ [Ho _]]]] := Hl.
    rich_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Ho Hi with "Ho"). iIntros "Ho".
    iAssert (rd_idle f t p q i seen) with "[Ht Ha Hb Ho Hrest]" as "Hidle". { by iFrame. }
    iApply (wps_switch _ _ _ _ rd_targets (Goto "#7") rd_cases _ Hi).
    { destruct op; intros j Hj; vm_compute in Hj; try discriminate. all: injection Hj as <-; by eexists. }
    destruct op.
    all: try by iApply (wps_rd_error env model runtime receiver owned t f p q i _ seen x y w Hl Hi ltac:(done)
      with "Htype Herror Hidle HP").
    - by iApply (wps_rd_boolean model runtime receiver owned env f t p q i _ seen x y w true Hl Hi ltac:(done)
        with "Hid Hretain Hidle HP").
    - by iApply (wps_rd_boolean model runtime receiver owned env f t p q i _ seen x y w false Hl Hi ltac:(done)
        with "Hid Hretain Hidle HP").
  Qed.
End Fallback.
