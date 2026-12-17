From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Input UCS4Allocate
  FromWideClass UnicodeJoinAllocate UnicodeUnitPeak UnicodeUnitFrame UnicodeUnitMeasure
  UnicodeUnitFill.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_fail width :=
  match width with ByteWidth => "#4" | ShortWidth => "#16" | LongWidth => "#27" end.
Definition uu_ok width :=
  match width with ByteWidth => "#5" | ShortWidth => "#17" | LongWidth => "#28" end.

Definition uu_alloc_stmt e width f :=
  (Val (uf_max f) <-{IntOp (unit_type width)} uu_measure e width f;
   Val (uf_res f) <-{PtrOp} Call (Val (uu_new e))
      [(use{IntOp i64} (Val (uf_count f)))%E; uu_limit width f];
   if{IntOp i32, Some "#3"}: BinOp (EqOp i32) PtrOp PtrOp
     (UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32)) (use{PtrOp} (Val (uf_res f)))
     then Goto (uu_fail width) else Goto (uu_ok width))%E.

Lemma uu_alloc_lookup e width f :
  uu_blocks e width f !! "#2" = Some (uu_alloc_stmt e width f).
Proof. by destruct width. Qed.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uu_request e width s Φ :=
    (∃ R K, uj_allocate (uu_new e) (character_count s) (fw_class s) R K ∗
      ((R -∗ Φ (val_of_loc NULL_loc)) ∧ (∀ p, K p -∗ uu_fill e width p s (Φ (val_of_loc p)))))%I.

  Lemma wps_uu_request e width f d q s Φ :
    0 < character_count s -> uu_native width s ->
    has_layout_loc d (it_layout (unit_type width)) ->
    pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 (character_count s) -∗
    uu_free width f -∗ d ↦{q} native_units width s -∗
    (d ↦{q} native_units width s -∗ uu_scan (uu_max e) d q width s) -∗
    uu_request e width s Φ -∗
    WPs Goto "#2" {{ uu_blocks e width f,
      uu_post width f (λ r, d ↦{q} native_units width s ∗ Φ r)%I }}.
  Proof.
    iIntros (Hn Hvalid Hd) "Hu Hn (Hr & Hm & Htemps) Hraw Hscan (%R & %K & Hmake & Hfinish)".
    iApply (wps_goto _ _ _ _ (uu_alloc_lookup e width f)). iNext. rewrite /uu_alloc_stmt.
    wps_bind. iApply (wp_uu_measure _ _ _ _ _ _ _ Hvalid with "Hu Hn Hraw Hscan").
    iIntros (v Hv) "Hu Hn Hraw". iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hm"). iIntros "Hm".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hn"). iIntros (nv Hnv) "Hn".
    iApply (wp_uu_limit _ _ _ _ (uu_limit_fits _ _ Hvalid) with "Hm").
    iIntros (u Hu') "Hm".
    iSpecialize ("Hmake" $! nv u with "[] []"); [done|done|].
    iApply (wp_wand with "Hmake"). iIntros (z) "Hspace".
    iApply (wps_unicode_space_left with "Hr Hspace"). iSplit.
    - iDestruct "Hfinish" as "[Hfail _]". iIntros "Hr HR".
      iApply (wps_goto _ _ _ (Return (NULL))%E); first by destruct width.
      iNext. iApply wps_return.
      iDestruct (forget_word with "Hu") as "Hu". iDestruct (forget_integer with "Hn") as "Hn".
      iDestruct (forget_integer with "Hm") as "Hm".
      rewrite /uu_post /uu_free. iFrame. by iApply "Hfail".
    - iDestruct "Hfinish" as "[_ Hok]". iIntros (p) "Hr HK".
      iApply (wps_goto _ _ _ (Goto "#3")); first by destruct width.
      iNext. by iApply (wps_uu_fill _ _ _ _ _ _ _ _ Hn Hvalid Hd
        with "Hr Hu Hn Hm Htemps Hraw (Hok HK)").
  Qed.
End Allocate.
