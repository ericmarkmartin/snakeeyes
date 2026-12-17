From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Input UCS4Widen
  UnicodeClass UnicodeMaximum FromWideClass UnicodeJoinText UnicodeSpanCopy UnicodeUnitPeak
  UnicodeUnitFrame UnicodeUnitRoute UnicodeUnitNarrow UnicodeUnitCopy UnicodeUnitBranch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  Definition uu_fill e width p s R :=
    match uu_route_for width (fw_class s) with
    | Some route => uu_write e p (uu_target route) s R
    | None => uk_copy (uu_copy e) (uu_data e) p (native_units width s) R
    end.

  Lemma wps_uu_tail e width f Φ :
    WPs Return (use{PtrOp} (Val (uf_res f))) {{ uu_blocks e width f, Φ }} -∗
    WPs uu_return width f {{ uu_blocks e width f, Φ }}.
  Proof.
    destruct width; first by iIntros "$".
    all: iIntros "H"; iApply (wps_goto _ _ _ (Return (use{PtrOp} (Val (uf_res f))))%E);
      [done|by iNext].
  Qed.

  Lemma wps_uu_result e width f p d n Φ :
    pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
    integer_field (uf_count f) i64 n -∗ uf_max f ↦|it_layout (unit_type width)| -∗
    uu_temps width f -∗ Φ (val_of_loc p) -∗
    WPs uu_return width f {{ uu_blocks e width f, uu_post width f Φ }}.
  Proof.
    iIntros "Hr Hu Hn Hm Htemps Hout".
    iDestruct (forget_word with "Hu") as "Hu". iDestruct (forget_integer with "Hn") as "Hn".
    iApply wps_uu_tail.
    wps_bind. iApply (read_cursor with "Hr"). iIntros "Hr". iApply wps_return.
    iDestruct (forget_word with "Hr") as "Hr". rewrite /uu_post /uu_free. by iFrame.
  Qed.

  (* The scan result is a bound for every individual character.
     This permits each narrowing cast, including after the final
     complete group of four. *)
  Lemma wps_uu_fill e width f p d q s Φ :
    0 < character_count s -> uu_native width s ->
    has_layout_loc d (it_layout (unit_type width)) ->
    pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
    integer_field (uf_count f) i64 (character_count s) -∗
    integer_field (uf_max f) (unit_type width) (class_limit (fw_class s)) -∗
    uu_temps width f -∗ d ↦{q} native_units width s -∗ uu_fill e width p s (Φ (val_of_loc p)) -∗
    WPs Goto "#3" {{ uu_blocks e width f,
      uu_post width f (λ r, d ↦{q} native_units width s ∗ Φ r)%I }}.
  Proof.
    iIntros (Hn Hvalid Hd) "Hr Hu Hn Hm Htemps Hraw Hfill".
    iApply (wps_uu_branch with "Hm"). iIntros "Hm".
    iDestruct (forget_integer with "Hm") as "Hm".
    have Hroute := uu_destination _ _ (uu_limit_fits _ _ Hvalid).
    rewrite /uu_next. iEval (rewrite /uu_fill) in "Hfill".
    destruct (uu_route_for width (fw_class s)) as [route|].
    - destruct Hroute as [<- Htarget].
      have Hfits := uj_representable _ _ (uu_class_fits _ (proj1 Hvalid)).
      rewrite -Htarget in Hfits.
      iApply (wps_uu_narrow e f route _ _ _ _ _ _ Hn Hd (proj2 Hvalid) Hfits
        with "Hr Hu Hn Htemps Hraw Hfill").
      iIntros "Hr Hu Hn Htemps Hraw Hout".
      have Hreturn : uu_return (uu_source route) f = Goto "#4" by destruct route.
      rewrite -Hreturn. iApply (wps_uu_result with "Hr Hu Hn Hm Htemps [Hraw Hout]"). by iFrame.
    - iApply (wps_uu_copy with "Hr Hu Hn Hraw Hfill").
      iIntros "Hr Hu Hn Hraw Hout".
      iApply (wps_uu_result with "Hr Hu Hn Hm Htemps [Hraw Hout]"). by iFrame.
  Qed.
End Fill.
