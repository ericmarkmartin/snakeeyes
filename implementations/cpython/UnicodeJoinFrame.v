From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ReserveCells UnicodeAppendCode.

(* PyUnicode_Concat and PyUnicode_Append use the same overflow check,
   maximum calculation and pair of character-copy calls. *)
Record uj_symbols := UJSymbols {
  uj_type : loc; uj_feature : loc; uj_empty : loc; uj_length : loc;
  uj_max : loc; uj_new : loc; uj_copy : loc;
  uj_overflow : loc; uj_message : loc; uj_set : loc
}.

Record uc_symbols := UCSymbols {
  uc_common : uj_symbols;
  uc_error : loc; uc_left_format : loc; uc_right_format : loc;
  uc_report : loc; uc_ensure : loc; uc_from : loc
}.

Definition uc_ensure_body e :=
  let b := uc_common e in
  impl_ensure_unicode (uc_error e) (uc_left_format e) (uj_feature b)
    (uj_type b) (uc_report e).

Definition uc_body e :=
  let b := uc_common e in
  impl_PyUnicode_Concat (uj_overflow b) (uc_error e) (uj_message b)
    (uc_right_format e) (uj_set b) (uj_feature b) (uc_from e) (uj_length b)
    (uj_max b) (uj_new b) (uj_type b) (uj_copy b) (uc_ensure e)
    (uc_report e) (uj_empty b).

Record ua_symbols := UASymbols {
  ua_common : uj_symbols;
  ua_type : loc; ua_file : loc; ua_occurred : loc; ua_ascii : loc; ua_dec : loc;
  ua_exact : loc; ua_bad : loc; ua_inc : loc; ua_kind : loc;
  ua_modifiable : loc; ua_resize : loc
}.

Definition ua_body e :=
  let b := ua_common e in
  impl_PyUnicode_Append (uj_overflow b) (ua_type e) (ua_file e) (uj_message b)
    (ua_occurred e) (uj_set b) (uj_feature b) (uj_length b) (ua_ascii e)
    (uj_max b) (uj_new b) (ua_dec e) (ua_exact e) (uj_type b) (ua_bad e)
    (uj_copy b) (ua_inc e) (ua_kind e) (uj_empty b) (ua_modifiable e) (ua_resize e).

Record uj_frame := UJFrame {
  uj_left : loc; uj_right : loc; uj_result : loc; uj_blank : loc;
  uj_n : loc; uj_m : loc; uj_total : loc; uj_a : loc; uj_b : loc
}.

Ltac uj_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Locals.
  Context `{!refinedcG Σ}.

  Definition uj_maxima s :=
    (uj_a s ↦|it_layout u32| ∗ uj_b s ↦|it_layout u32|)%I.
  Definition uj_lengths s :=
    (uj_n s ↦|it_layout i64| ∗ uj_m s ↦|it_layout i64| ∗ uj_total s ↦|it_layout i64|)%I.
  Definition uj_temps s :=
    (uj_result s ↦|void*| ∗ uj_blank s ↦|void*| ∗ uj_lengths s ∗ uj_maxima s)%I.
  Definition uj_locals s :=
    (uj_left s ↦|void*| ∗ uj_right s ↦|void*| ∗ uj_temps s)%I.

  Definition uj_args s p q :=
    (pointer_word (uj_left s) p ∗ pointer_word (uj_right s) q)%I.

  Lemma uj_close s p q :
    uj_args s p q -∗ uj_temps s -∗ uj_locals s.
  Proof.
    iIntros "[Ha Hb] Hs". iFrame "Hs". iSplitL "Ha"; by iApply forget_word.
  Qed.
End Locals.
