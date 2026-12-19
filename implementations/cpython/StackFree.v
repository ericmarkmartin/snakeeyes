From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack Branch Ssize PointerArray.
From SnakeEyes.CPython Require Import ReserveCells StackFreeFrame StackFreeLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Release.
  Context `{!refinedcG Σ}.

  Definition sf_calls e array names q xs n R :=
    (WP call_ptr (sf_size e) names {{ v,
      ⌜val_to_Z v i64 = Some n⌝ ∗
      sf_drops e xs (pointer_array array q xs -∗
        WP call_pair (sf_tail e) array names {{ _, R }}) }})%I.

  (* The element releases can mutate the runtime but must preserve the
     physical array. Read the length of the names tuple before any of
     these releases. The original keyword dictionary is never touched. *)
  Lemma wp__PyStack_UnpackDict_Free e api array names v nargs nkw q xs R :
    val_to_Z v i64 = Some nargs -> nkw + nargs = Z.of_nat (length xs) ->
    Z.of_nat (length xs) ≤ max_int i64 ->
    fntbl_entry api (sf_body e) -∗ pointer_array array q xs -∗
    sf_calls e array names q xs nkw R -∗ WP call_three api array v names {{ _, R }}.
  Proof.
    iIntros (Hv Hlen Hfit) "Hfn Hxs Hcalls".
    iApply (wp_sf_frame _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f Ha Hb) "Ha Hn Hb Hi Hk".
    sf_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_cast_loc _ _ names); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcalls"). iIntros (c) "[%Hc Hdrops]".
    iDestruct "Hn" as (u [Hn Hu]) "Hn".
    iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hu with "Hn"). iIntros "Hn".
    iPoseProof (forget_int _ _ _ _ Hn Hu with "Hn") as "Hn".
    iApply (wp_int_arithop _ _ _ _ nkw nargs (nkw+nargs)); [done|done|done| |].
    { rewrite Hlen. split; last done. change (-2^63 ≤ Z.of_nat (length xs)). lia. }
    iIntros (r Hr). iNext.
    have Hsum := val_to_of_Z _ _ _ _ Hr.
    iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first exact (val_to_Z_length _ _ _ Hsum).
    iIntros (Hk) "Hk". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done. iIntros (Hi) "Hi".
    iApply (wps_sf_loop e f array q [] xs (nkw+nargs) _ _ Hlen
      with "[$Ha] [Hi] [Hk] Hxs Hdrops"); first done.
    - iExists (i2v 0 i64). by iFrame.
    - iExists r. by iFrame.
    - iIntros "[_ Ha] Hi Hk Hxs Hlast".
      sf_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "(Hlast Hxs)"). iIntros (ignored) "HR". iApply wps_exprs.
      iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Release.
