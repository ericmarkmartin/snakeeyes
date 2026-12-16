From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Frame UCS4Widen UCS4Group UCS4Step
  UCS4Loop UnicodeCopyFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Only the three widening arms can be selected by a concatenation.
   Source and target are widths in bytes, independent of the ASCII bit. *)
Inductive cw_route := Grow12 | Grow14 | Grow24.

Definition cw_source route := match route with Grow24 => ShortWidth | _ => ByteWidth end.
Definition cw_target route := match route with Grow12 => ShortWidth | _ => LongWidth end.

Lemma cw_unequal route : unit_kind (cw_source route) ≠ unit_kind (cw_target route).
Proof. by destruct route. Qed.

Lemma cw_widens route : units_widen (cw_source route) (cw_target route).
Proof.
  destruct route; intros c.
  - change (0 ≤ c ≤ 255 -> 0 ≤ c ≤ 65535). lia.
  - exact (unit_widens c ByteWidth).
  - exact (unit_widens c ShortWidth).
Qed.

Lemma cw_choose src dst : unit_kind src < unit_kind dst ->
  ∃ route, cw_source route = src ∧ cw_target route = dst.
Proof.
  destruct src, dst; try done.
  - by exists Grow12.
  - by exists Grow14.
  - by exists Grow24.
Qed.

(* cv_start is the earlier cached source data pointer. This expansion
   actually repeats PyUnicode_DATA when it starts the two cursors.
   Only the other five slots are used in the conversion macro. *)
Definition cw_slots s route :=
  let k := cc_slot s in let make := ConvertSlots (cc_from_data s) in
  match route with
  | Grow12 => make (k 3%nat) (k 25%nat) (k 15%nat) (k 16%nat) (k 34%nat)
  | Grow14 => make (k 27%nat) (k 17%nat) (k 4%nat) (k 21%nat) (k 20%nat)
  | Grow24 => make (k 9%nat) (k 7%nat) (k 12%nat) (k 26%nat) (k 32%nat)
  end.

Definition cw_enter route := match route with Grow12 => "#10" | Grow14 => "#21" | Grow24 => "#32" end.
Definition cw_again route := match route with Grow12 => "#11" | Grow14 => "#22" | Grow24 => "#33" end.
Definition cw_init route := match route with Grow12 => "#12" | Grow14 => "#23" | Grow24 => "#34" end.
Definition cw_done route := match route with Grow12 => "#13" | Grow14 => "#24" | Grow24 => "#35" end.

Definition cw_test route (group : bool) :=
  match route with
  | Grow12 => if group then "#14" else "#17"
  | Grow14 => if group then "#25" else "#28"
  | Grow24 => if group then "#36" else "#39"
  end.
Definition cw_body route (group : bool) :=
  match route with
  | Grow12 => if group then "#15" else "#18"
  | Grow14 => if group then "#26" else "#29"
  | Grow24 => if group then "#37" else "#40"
  end.
Definition cw_exit route (group : bool) :=
  match route with
  | Grow12 => if group then "#16" else "#19"
  | Grow14 => if group then "#27" else "#30"
  | Grow24 => if group then "#38" else "#41"
  end.

Lemma cw_test_lookup e s route group :
  cc_blocks e s !! cw_test route group =
    Some (native_test (cw_slots s route) group (cw_body route group) (cw_exit route group)).
Proof. by destruct route, group. Qed.

Lemma cw_body_lookup e s route group :
  cc_blocks e s !! cw_body route group =
    Some (native_step (cw_slots s route) (cw_source route) (cw_target route)
      group (Goto (cw_test route group))).
Proof. by destruct route, group. Qed.

Section Slots.
  Context `{!refinedcG Σ}.

  Definition cw_temps a :=
    (cv_iter a ↦|void*| ∗ cv_out a ↦|void*| ∗ cv_end a ↦|void*| ∗
      cv_until a ↦|void*| ∗ cv_count a ↦|it_layout i64|)%I.

  Lemma cw_slots_open e s route :
    cc_temps e s -∗ cw_temps (cw_slots s route) ∗
      (cw_temps (cw_slots s route) -∗ cc_temps e s).
  Proof.
    rewrite /cc_temps /cc_temps_of /cc_slots /cc_body /=.
    iIntros "(S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 &
      S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18 & S19 &
      S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27 & S28 & S29 &
      S30 & S31 & S32 & S33 & S34 & S35 & S36 & S37 & _)".
    destruct route.
    1: iSplitL "S3 S25 S15 S16 S34"; [by iFrame|iIntros "(S3 & S25 & S15 & S16 & S34)"].
    2: iSplitL "S27 S17 S4 S21 S20"; [by iFrame|iIntros "(S27 & S17 & S4 & S21 & S20)"].
    3: iSplitL "S9 S7 S12 S26 S32"; [by iFrame|iIntros "(S9 & S7 & S12 & S26 & S32)"].
    all: by iFrame "S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14
      S15 S16 S17 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27 S28 S29 S30 S31
      S32 S33 S34 S35 S36 S37".
  Qed.
End Slots.
