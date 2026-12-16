From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells BufferMethods UCS4Widen
  WideCharFrame WideCharCall WideCharStorage WideCharRow WideCharLimits.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wa_result cap (old : option val) s :=
  if present old then copied cap s else character_count s + 1.
Definition wa_written cap (old : option val) s :=
  if present old then writes cap s else [].

Section CallerBuffer.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_wa_copy e links f h path width s p cap old Φ :
    0 ≤ cap -> pointer_word (wa_text f) h -∗ pointer_word (wa_out f) p -∗
    integer_field (wa_x f) i64 (character_count (writes cap s)) -∗
    integer_field (wa_y f) i64 (copied cap s) -∗
    wc_row e links h path width s -∗ target Wide p cap (Some old) [] -∗
    (∀ v, ⌜val_to_Z v i64 = Some (copied cap s)⌝ -∗
      wc_row e links h path width s -∗ target Wide p cap (Some old) (writes cap s) -∗ Φ v) -∗
    WPs Goto "#4" {{ wa_blocks e f false, wa_post f false Φ }}.
  Proof.
    iIntros (Hcap) "Ha Hb Hx Hy Hrow Htarget Hnext".
    iAssert (⌜valid_text s⌝)%I as %Hvalid; first by iDestruct "Hrow" as "[[_ $] _]".
    have Hparts : terminated s = (writes cap s ++ skipn (Z.to_nat cap) (terminated s))%list
      by rewrite /writes firstn_skipn.
    have Hfits : character_count (writes cap s) ≤ cap by rewrite writes_length; lia.
    iDestruct (wchar_room _ _ _ _ (valid_prefix _ _ _ Hvalid Hparts) Hfits
      with "Htarget") as "[Hdst Hclose]".
    wide_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha". iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_read_integer with "Hx"). iIntros (v Hv) "Hx".
    iApply (wp_wchar_prefix _ _ _ _ _ _ _ _ _ _ _ Hparts Hv with "Hrow Hdst").
    iIntros "Hrow Hdst". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_read_integer with "Hy"). iIntros (u Hu) "Hy".
    iApply wps_return. iDestruct (forget_integer with "Hy") as "Hy".
    iApply (wa_forget f false h p (character_count (writes cap s)) with "[$Ha $Hb $Hx $Hy]").
    by iApply ("Hnext" with "[//] Hrow (Hclose Hdst)").
  Qed.

  (* NULL requests the full count including one terminator, even if
     the capacity argument is negative. It never calls the copy helper. *)
  Lemma wps_wa_into e links f h path width s p cap old Φ :
    wide_allowed (present old) cap ->
    wa_args f false h p cap -∗ wc_row e links h path width s -∗
    target Wide p cap old [] -∗
    (∀ v, ⌜val_to_Z v i64 = Some (wa_result cap old s)⌝ -∗
      wc_row e links h path width s -∗ target Wide p cap old (wa_written cap old s) -∗ Φ v) -∗
    WPs Goto "#2" {{ wa_blocks e f false, wa_post f false Φ }}.
  Proof.
    iIntros (Hallowed) "(Ha & Hb & Hx & Hy) Hrow Htarget Hnext".
    iAssert (⌜character_count s < max_int i64⌝)%I as %Hbound;
      first by iDestruct "Hrow" as "[[$ _] _]".
    wide_jump. wps_bind. iApply (wp_wchar_length with "Ha Hrow"). iIntros (v Hv) "Ha Hrow".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hy"). iIntros "Hy".
    wps_bind. iApply wp_left_operand. iApply (read_cursor with "Hb"). iIntros "Hb".
    destruct old as [old|].
    - have Hcap := Hallowed eq_refl.
      iAssert (⌜p ≠ NULL_loc⌝ ∗ loc_in_bounds p 0)%I as "#Hp".
      { iDestruct "Htarget" as "[(%Hnz & _) Hbytes]".
        iSplit; first by iPureIntro; intros ->. by iApply heap_mapsto_loc_in_bounds_0. }
      iDestruct "Hp" as "[%Hp #Hbnd]". iApply (wp_pointer_null with "[]");
        first by iApply wp_if_precond_alloc.
      rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      wide_jump. iApply (wps_wa_limits _ _ _ _ _ Hcap Hbound with "Hx Hy"). iIntros "Hx Hy".
      by iApply (wps_wa_copy _ _ _ _ _ _ _ _ _ _ _ Hcap
        with "Ha Hb Hx Hy Hrow Htarget Hnext").
    - iDestruct "Htarget" as %[-> _]. iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      wide_jump. wps_bind. iApply (wp_wchar_count _ _ _ Hbound with "Hy"). iIntros (u Hu) "Hy".
      iApply wps_return. iDestruct (forget_integer with "Hy") as "Hy".
      iApply (wa_forget f false h NULL_loc cap with "[$Ha $Hb $Hx $Hy]").
      by iApply ("Hnext" with "[//] Hrow [//]").
  Qed.
End CallerBuffer.
