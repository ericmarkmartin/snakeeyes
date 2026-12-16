From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Indexed Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell SequenceCheck UCS4Widen
  UnicodeJoinFrame UnicodeJoinMeasure UnicodeJoinCreate UnicodeJoinCopy
  UnicodeAppendFrame UnicodeAppendClear UnicodeAppendArguments.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Extend.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (R : iProp Σ) (Φ : val -> iProp Σ).

  (* Reload the slot after successful resizing. The old object address
     need not be valid anymore. The offset is measured in characters. *)
  Definition ua_extended e pv q n m R :=
    (∃ r, pointer_word pv r ∗
      uj_copy_at (ua_common e) r n q m (pointer_word pv r -∗ R))%I.

  Definition ua_extend e pv q n m Φ :=
    (∀ nv, ⌜val_to_Z nv i64 = Some (Z.of_nat (n + m))⌝ -∗
      WP call_index (ua_resize e) pv nv {{ v, ∃ status,
        ⌜val_to_Z v i32 = Some status⌝ ∗
        if bool_decide (status ≠ 0) then ua_cleanup e pv Φ
        else ua_extended e pv q n m (Φ VOID) }})%I.

  Lemma wps_ua_extended e s pv p q n m Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_blank (ua_shared s) ↦|void*| -∗
    uj_ready (ua_shared s) n m -∗ ua_extended e pv q n m (Φ VOID) -∗
    WPs Goto "#13" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Ha Hclear] [Hp Hq] Hz (Hr & ((Hn & Hm) & Hk) & Hmax) (%r & Hslot & Hcopy)".
    iPoseProof (read_cursor (ua_slot s) pv) as "#Hlocal".
    iPoseProof (read_word _ _ _ r with "Hlocal") as "#Hdest".
    iPoseProof (read_uj_local (uj_n (ua_shared s)) n) as "#Hoffset".
    uj_jump. iApply (wps_uj_copy with "Hdest Hoffset [$Ha $Hslot] Hn Hq Hm Hcopy").
    iIntros "[Ha Hslot] Hn Hq Hm Hout". iSpecialize ("Hout" with "Hslot").
    iApply (wps_ua_return with "[$Ha $Hclear] [-Hout] Hout").
    iApply (uj_close with "[$Hp $Hq]").
    by iApply (uj_release_ready _ n m with "[$Hr $Hn $Hm $Hk $Hmax] Hz").
  Qed.

  Lemma wps_ua_extend e s pv p q n m Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_blank (ua_shared s) ↦|void*| -∗
    uj_ready (ua_shared s) n m -∗ ua_extend e pv q n m Φ -∗
    WPs Goto "#12" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Ha Hclear] Hargs Hz (Hr & (Hmeasured & Hk) & Hmax) Hgrow".
    uj_jump. wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_read_integer with "Hk"). iIntros (nv Hnv) "Hk".
    iApply (wp_wand with "(Hgrow [])"); first done. iIntros (v) "(%status & %Hv & Hnext)".
    iApply (wp_int_ne _ _ _ _ 0 _ Hv); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (status ≠ 0)).
    - uj_jump. iDestruct "Hnext" as (old) "[Hslot Herror]".
      iApply (wps_ua_error with "[$Ha $Hclear] [-Hslot Herror] Hslot Herror").
      iApply (uj_close with "Hargs").
      by iApply (uj_release_ready _ n m with "[$Hr $Hmeasured $Hk $Hmax] Hz").
    - uj_jump. by iApply (wps_ua_extended with
        "[$Ha $Hclear] Hargs Hz [$Hr $Hmeasured $Hk $Hmax] Hnext").
  Qed.
End Extend.
