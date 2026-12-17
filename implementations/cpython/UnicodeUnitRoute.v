From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Frame UCS4Step UCS4Loop
  UnicodeCopyCases UnicodeUnitFrame.

Local Open Scope string_scope.

(* When the slice's maximum fits a smaller storage width, the
   constructor chooses one of three expansions of CONVERT_BYTES. *)
Inductive uu_route := Shrink21 | Shrink41 | Shrink42.

Definition uu_source route := match route with Shrink21 => ShortWidth | _ => LongWidth end.
Definition uu_target route := match route with Shrink42 => ShortWidth | _ => ByteWidth end.

Definition uu_slots f route :=
  match route with Shrink42 => uf_to_short f | _ => uf_to_byte f end.

Definition uu_enter route := match route with Shrink21 => "#6" | Shrink41 => "#5" | Shrink42 => "#16" end.
Definition uu_again route := match route with Shrink21 => "#7" | Shrink41 => "#6" | Shrink42 => "#17" end.
Definition uu_init route := match route with Shrink21 => "#8" | Shrink41 => "#7" | Shrink42 => "#18" end.
Definition uu_done route := match route with Shrink21 => "#9" | Shrink41 => "#8" | Shrink42 => "#19" end.

Definition uu_test route (group : bool) :=
  match route with
  | Shrink21 => if group then "#10" else "#13"
  | Shrink41 => if group then "#9" else "#12"
  | Shrink42 => if group then "#20" else "#23"
  end.
Definition uu_step route (group : bool) :=
  match route with
  | Shrink21 => if group then "#11" else "#14"
  | Shrink41 => if group then "#10" else "#13"
  | Shrink42 => if group then "#21" else "#24"
  end.
Definition uu_exit route (group : bool) :=
  match route with
  | Shrink21 => if group then "#12" else "#15"
  | Shrink41 => if group then "#11" else "#14"
  | Shrink42 => if group then "#22" else "#25"
  end.

Lemma uu_test_lookup e f route group :
  uu_blocks e (uu_source route) f !! uu_test route group =
    Some (native_test (uu_slots f route) group (uu_step route group) (uu_exit route group)).
Proof. by destruct route, group. Qed.

Lemma uu_step_lookup e f route group :
  uu_blocks e (uu_source route) f !! uu_step route group =
    Some (native_step (uu_slots f route) (uu_source route) (uu_target route)
      group (Goto (uu_test route group))).
Proof. by destruct route, group. Qed.

Section Slots.
  Context `{!refinedcG Σ}.

  Lemma uu_slots_open f route :
    uu_temps (uu_source route) f -∗ cw_temps (uu_slots f route) ∗
      (cw_temps (uu_slots f route) -∗ uu_temps (uu_source route) f).
  Proof.
    destruct route.
    - iIntros "$". by iIntros "$".
    - iIntros "[$ H]". iIntros "H'". by iFrame.
    - iIntros "[H $]". iIntros "H'". by iFrame.
  Qed.

  Lemma wps_uu_exit e f route Φ :
    WPs Goto "#4" {{ uu_blocks e (uu_source route) f, Φ }} -∗
    WPs Goto (uu_exit route false) {{ uu_blocks e (uu_source route) f, Φ }}.
  Proof.
    iIntros "Hnext".
    iApply (wps_goto _ _ _ (Goto (uu_again route))); first by destruct route. iNext.
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32
      then Goto (uu_init route) else Goto (uu_done route))%E); first by destruct route.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto "#4")); first by destruct route. by iNext.
  Qed.
End Slots.
