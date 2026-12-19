From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import IntegerCell UnicodeUnit UnicodeKindDispatch
  UnicodeComparePlan UnicodeCompareFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uo_first x :=
  match x with ByteWidth => "#7" | ShortWidth => "#8" | LongWidth => "#9" end.

Definition uo_entry arm :=
  match arm with
  | UOBytes => "#79" | UOWide => "#18"
  | UOLoop k => match k with
    | UO12 => "#80" | UO14 => "#81" | UO21 => "#46" | UO22 => "#47"
    | UO24 => "#48" | UO41 => "#16" | UO42 => "#17" end
  end.

Definition uo_invalid x :=
  match x with ByteWidth => "#84" | ShortWidth => "#52" | LongWidth => "#22" end.

Definition uo_targets next := [Goto (next ByteWidth); Goto (next ShortWidth); Goto (next LongWidth)].
Definition uo_switch (a : loc) next bad :=
  Switch i32 (use{IntOp i32} (Val a))%E uk_cases (uo_targets next) (Goto bad).

Lemma uo_inner e a b f x :
  uo_blocks e a b f !! uo_first x =
    Some (uo_switch (f "kind2") (λ y, uo_entry (uo_select x y)) (uo_invalid x)).
Proof. by destruct x. Qed.

Section Switch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_uo_switch k x next bad Q Φ :
    integer_field k i32 (unit_kind x) -∗
    (k ↦|it_layout i32| -∗ WPs Goto (next x) {{ Q, Φ }}) -∗
    WPs uo_switch k next bad {{ Q, Φ }}.
  Proof.
    iIntros "Hk Hnext". rewrite /uo_switch /uo_targets. wps_bind.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iDestruct (forget_integer with "Hk") as "Hk".
    iApply (wps_switch _ _ _ _ (uo_targets next) (Goto bad) uk_cases _ Hv).
    - intros i. destruct x; rewrite /uk_cases !lookup_insert lookup_empty;
        repeat case_decide; try discriminate; try congruence; intros [= <-]; by eexists.
    - destruct x; by iApply ("Hnext" with "Hk").
  Qed.

  (* Only 1, 2 and 4 reach the switches. Neither default has a
     proof premise for __builtin_unreachable. *)
  Lemma wps_uo_select e a b f x y Φ :
    integer_field (f "kind1") i32 (unit_kind x) -∗
    integer_field (f "kind2") i32 (unit_kind y) -∗
    (f "kind1" ↦|it_layout i32| -∗ f "kind2" ↦|it_layout i32| -∗
       WPs Goto (uo_entry (uo_select x y)) {{ uo_blocks e a b f, Φ }}) -∗
    WPs uo_switch (f "kind1") uo_first "#11" {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros "Hx Hy Hnext".
    iApply (wps_uo_switch with "Hx"). iIntros "Hx".
    iApply (wps_goto _ _ _ _ (uo_inner _ _ _ _ _)). iNext.
    iApply (wps_uo_switch with "Hy"). by iApply ("Hnext" with "Hx").
  Qed.
End Switch.
