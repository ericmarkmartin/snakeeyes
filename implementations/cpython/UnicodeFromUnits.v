From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Input
  UnicodeKindFrame UnicodeFirstUnit UnicodeUnitPeak UnicodeUnitFrame
  UnicodeUnitSingle UnicodeUnitAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_zero width :=
  match width with ByteWidth => "#8" | ShortWidth => "#20" | LongWidth => "#31" end.
Definition uu_constant width :=
  match width with ByteWidth => "#10" | ShortWidth => "#22" | LongWidth => "#33" end.
Definition uu_positive width :=
  match width with ByteWidth => "#12" | ShortWidth => "#24" | LongWidth => "#35" end.
Definition uu_many width :=
  match width with ByteWidth => "#7" | ShortWidth => "#19" | LongWidth => "#30" end.

Lemma uu_zero_lookup e width f :
  uu_blocks e width f !! "#0" =
    Some (if{IntOp i32, Some "#1"}: uk_size_eq (uf_count f) 0
      then Goto (uu_zero width) else Goto (uu_positive width))%E.
Proof. by destruct width. Qed.

Lemma uu_one_lookup e width f :
  uu_blocks e width f !! "#1" =
    Some (if{IntOp i32, Some "#2"}: uk_size_eq (uf_count f) 1
      then Goto (uu_one width) else Goto (uu_many width))%E.
Proof. by destruct width. Qed.

Section Units.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (s : text).

  (* The singleton cache and empty string bypass the scanner.
     Only larger inputs make a fresh allocation request. *)
  Definition uu_work e width d q s Φ :=
    match s with
    | [] => (WP Call (Val (uu_empty e)) [] {{ Φ }})%I
    | [c] => uu_character e width c Φ
    | _ => ((d ↦{q} native_units width s -∗ uu_scan (uu_max e) d q width s) ∗
        uu_request e width s Φ)%I
    end.

  Lemma wps_uu_zero e width f d q Φ :
    pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 0 -∗
    uu_free width f -∗ d ↦{q} native_units width [] -∗ uu_work e width d q [] Φ -∗
    WPs Goto (uu_zero width) {{ uu_blocks e width f,
      uu_post width f (λ r, d ↦{q} native_units width [] ∗ Φ r)%I }}.
  Proof.
    iIntros "Hu Hn Hfree Hraw Hwork".
    iApply (wps_goto _ _ _ (Goto (uu_constant width))); first by destruct width. iNext.
    iApply (wps_goto _ _ _ (Return (Call (Val (uu_empty e)) []))); first by destruct width.
    iNext. wps_bind. iApply (wp_wand with "Hwork"). iIntros (r) "Hout".
    iDestruct (forget_word with "Hu") as "Hu". iDestruct (forget_integer with "Hn") as "Hn".
    iApply wps_return. rewrite /uu_post. by iFrame.
  Qed.

  Theorem wp__PyUnicode_FromUCS api e width d q s Φ :
    uu_native width s -> has_layout_loc d (it_layout (unit_type width)) ->
    fntbl_entry api (uu_body e width) -∗ d ↦{q} native_units width s -∗
    uu_work e width d q s Φ -∗
    uk_call api d (character_count s) (λ r, d ↦{q} native_units width s ∗ Φ r)%I.
  Proof.
    iIntros (Hvalid Hd) "Hfn Hraw Hwork".
    iApply (wp_uu_frame with "Hfn"). iIntros (f) "Hu Hn Hfree".
    iApply (wps_goto _ _ _ _ (uu_zero_lookup e width f)). iNext. wps_bind.
    iApply (read_uk_size _ _ 0 ltac:(by left) with "Hn"). iIntros (v Hv) "Hn".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct s as [|c s].
    - by iApply (wps_uu_zero with "Hu Hn Hfree Hraw Hwork").
    - have Hnz : character_count (c :: s) ≠ 0 by rewrite /character_count /=; lia.
      rewrite (bool_decide_eq_false_2 _ Hnz).
      iApply (wps_goto _ _ _ (Goto "#1")); first by destruct width. iNext.
      iApply (wps_goto _ _ _ _ (uu_one_lookup e width f)). iNext. wps_bind.
      iApply (read_uk_size _ _ 1 ltac:(by right) with "Hn"). iIntros (u Hu') "Hn".
      iApply (wps_if _ _ _ _ _ _ _ _ Hu'). destruct s as [|b s].
      + have Hc : c ∈ unit_type width by destruct Hvalid as [_ H]; inversion H.
        by iApply (wps_uu_one _ _ _ _ _ _ _ Hd Hc with "Hu Hn Hfree Hraw Hwork").
      + have Hmany : 1 < character_count (c :: b :: s) by rewrite /character_count /=; lia.
        rewrite (bool_decide_false (character_count (c :: b :: s) = 1)); last lia.
        iApply (wps_goto _ _ _ (Goto "#2")); first by destruct width. iNext.
        iDestruct "Hwork" as "[Hscan Hmake]".
        by iApply (wps_uu_request _ _ _ _ _ (c :: b :: s) _ ltac:(lia) Hvalid Hd
          with "Hu Hn Hfree Hraw Hscan Hmake").
  Qed.
End Units.
